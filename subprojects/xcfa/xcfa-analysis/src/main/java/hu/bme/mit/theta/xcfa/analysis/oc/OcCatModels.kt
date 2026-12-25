/*
 *  Copyright 2026 Budapest University of Technology and Economics
 *
 *  Licensed under the Apache License, Version 2.0 (the "License");
 *  you may not use this file except in compliance with the License.
 *  You may obtain a copy of the License at
 *
 *      http://www.apache.org/licenses/LICENSE-2.0
 *
 *  Unless required by applicable law or agreed to in writing, software
 *  distributed under the License is distributed on an "AS IS" BASIS,
 *  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 *  See the License for the specific language governing permissions and
 *  limitations under the License.
 */
package hu.bme.mit.theta.xcfa.analysis.oc

import hu.bme.mit.theta.xcfa.analysis.oc.Cat.ACQ
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.F
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.M
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.R
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.REL
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.W
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.co
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.fr
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.ident
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.loc
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.po
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.poloc
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.rf
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.rfe
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.rmw
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.times
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.uniproc

/**
 * The memory models of the OC checkers. A model is only its CAT definition: which checker decides
 * it, and whether graph k-induction may use it, follows from the definition ([PpoFragment]).
 */
internal object OcCatModels {

  /** Full barriers: seq_cst fences and stores, and locked read-modify-writes (fence events). */
  private val FULL = (F and Cat.SC) or (W and Cat.SC)

  /** The C11 orders of a hardware model with all four orders relaxed between locations. */
  private val c11Barriers =
    (po then ident(FULL)) or
      (ident(FULL) then po) or
      (ident(R and ACQ) then po) or
      (po then ident(W and REL)) or
      (ident(R) then po then ident(F and ACQ)) or
      (ident(F and ACQ) then po) or
      (po then ident(F and REL)) or
      (ident(F and REL) then po then ident(W))

  /** The program order between memory accesses, without the [relaxed] pairs. */
  private fun ppo(vararg relaxed: CatRel): CatRel =
    relaxed.fold(po and (M * M)) { kept, pair -> kept - pair }

  val SC = cat("SC") { acyclic(po or rf or co or fr) }

  /** Coherence and an acyclic `po | rf`, without a global order of the writes. */
  val WSC =
    cat("WSC") {
      acyclic(uniproc)
      acyclic(po or rf)
    }

  /** x86-TSO: a write may be delayed past later reads, and a read may read its own buffer. */
  val TSO =
    cat("TSO", lockedRmw = true) {
      acyclic(uniproc)
      acyclic(ppo(W * R) or (po then ident(FULL)) or (ident(FULL) then po) or rfe or co or fr)
    }

  /** SPARC PSO: TSO, with writes to different locations also reordered. */
  val PSO =
    cat("PSO", lockedRmw = true) {
      acyclic(uniproc)
      acyclic(
        ppo(W * R, (W * W) - loc) or
          (po then ident(FULL)) or
          (ident(FULL) then po) or
          (po then ident(W and REL)) or
          (ident(W) then po then ident(F and REL)) or
          (ident(F and REL) then po then ident(W)) or
          rfe or
          co or
          fr
      )
    }

  /** Only reads of different locations are reordered. */
  val RR = cat("RR") { acyclic(ppo((R * R) - loc) or c11Barriers or rf or co or fr) }

  /** Only a read and a later write of different locations are reordered. */
  val RW = cat("RW") { acyclic(ppo((R * W) - loc) or c11Barriers or rf or co or fr) }

  /** Only writes of different locations are reordered. */
  val WW = cat("WW") { acyclic(ppo((W * W) - loc) or c11Barriers or rf or co or fr) }

  /** A write and a later read of different locations are reordered, without store buffers. */
  val WR = cat("WR") { acyclic(ppo((W * R) - loc) or c11Barriers or rf or co or fr) }

  /** SPARC RMO: every pair of different locations, and a write and a read of its buffer. */
  val RMO =
    cat("RMO", lockedRmw = true) {
      acyclic(uniproc)
      acyclic(
        ppo(W * R, (R * R) - loc, (R * W) - loc, (W * W) - loc) or c11Barriers or rfe or co or fr
      )
    }

  /** Reads are reordered even at the same location (Alpha's lack of read-read coherence). */
  val ALPHA = cat("ALPHA") { acyclic(ppo(R * R) or c11Barriers or rf or co or fr) }

  /** RC11 (Lahav et al., PLDI 2017), with every access atomic. */
  val RC11 = rc11("RC11", declaredWindow = WindowState.OWN_STATE, accelerator = Rc11Accelerator)

  /** [RC11] by the generic encoding, to cross-check [Rc11Accelerator]. */
  val RC11_CAT = rc11("RC11_CAT")

  private fun rc11(
    name: String,
    declaredWindow: WindowState? = null,
    accelerator: CatAccelerator? = null,
  ) =
    cat(name, failedCasReads = true, declaredWindow = declaredWindow, accelerator = accelerator) {
      val rs = ident(W) then poloc.opt then ident(W) then (rf then rmw).star
      val sw =
        ident(REL) then
          (ident(F) then po).opt then
          rs then
          rf then
          ident(R) then
          (po then ident(F)).opt then
          ident(ACQ)
      val hb = (po or sw).plus
      val eco = (rf or co or fr).plus
      val poNotLoc = po - loc
      val scb = po or (poNotLoc then hb then poNotLoc) or (hb and loc) or co or fr
      val fsc = ident(F and Cat.SC)
      val pscBase =
        (ident(Cat.SC) or (fsc then hb.opt)) then scb then (ident(Cat.SC) or (hb.opt then fsc))
      val pscF = fsc then (hb or (hb then eco then hb)) then fsc
      irreflexive(hb then eco.opt)
      empty(rmw and (fr then co))
      acyclic(pscBase or pscF)
      acyclic(po or rf)
    }
}
