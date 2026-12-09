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
package hu.bme.mit.theta.xcfa.analysis.dss.actor

import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.xcfa.model.XcfaLocation
import java.io.DataInputStream
import java.io.DataOutputStream

// The encoding of what `--dss-executor PROCESS` sends between the main process and its workers:
// block-bound messages and witnesses, with expressions and locations through [DssExprCodec].

private const val MESSAGE_POST_CONDITION = 1
private const val MESSAGE_VIOLATION_CONDITION = 2
private const val MESSAGE_RESTRICTION = 3

/** A restriction's targets are routing only: the worker's block is the target. */
internal fun writeMessage(out: DataOutputStream, codec: DssExprCodec, message: DssMessage) {
  when (message) {
    is DssPostConditionMessage -> {
      out.writeByte(MESSAGE_POST_CONDITION)
      writeString(out, message.senderId)
      writeExprs(out, codec, message.postconditions)
      writeExprs(out, codec, message.precision)
      val provenance = message.provenance
      out.writeBoolean(provenance != null)
      if (provenance != null) {
        out.writeInt(provenance.version)
        out.writeInt(provenance.inputs.size)
        for ((sender, version) in provenance.inputs) {
          writeString(out, sender)
          out.writeInt(version)
        }
      }
      out.writeBoolean(message.restricted)
      out.writeBoolean(message.observerOnly)
    }
    is DssViolationConditionMessage -> {
      out.writeByte(MESSAGE_VIOLATION_CONDITION)
      writeString(out, message.senderId)
      out.writeBoolean(message.violationCondition != null)
      message.violationCondition?.let { codec.write(out, it) }
      out.writeBoolean(message.addsPath)
      out.writeInt(message.origin.size)
      message.origin.forEach { writeString(out, it) }
    }
    is DssRestrictionMessage -> {
      out.writeByte(MESSAGE_RESTRICTION)
      writeString(out, message.senderId)
      codec.write(out, message.restriction)
    }
    else -> error("A block behavior does not send ${message.type} messages")
  }
}

internal fun readMessage(input: DataInputStream, codec: DssExprCodec): DssMessage =
  when (val kind = input.readUnsignedByte()) {
    MESSAGE_POST_CONDITION ->
      DssPostConditionMessage(
        readString(input),
        readExprs(input, codec),
        readExprs(input, codec).toSet(),
        provenance =
          if (!input.readBoolean()) null
          else
            SummaryProvenance(
              input.readInt(),
              List(input.readInt()) { readString(input) to input.readInt() }.toMap(),
            ),
        restricted = input.readBoolean(),
        observerOnly = input.readBoolean(),
      )
    MESSAGE_RESTRICTION -> DssRestrictionMessage(readString(input), codec.read(input))
    MESSAGE_VIOLATION_CONDITION ->
      DssViolationConditionMessage(
        readString(input),
        if (input.readBoolean()) codec.read(input) else null,
        addsPath = input.readBoolean(),
        origin = List(input.readInt()) { readString(input) }.toSet(),
      )
    else -> error("Unknown DSS message kind $kind")
  }

private fun writeExprs(
  out: DataOutputStream,
  codec: DssExprCodec,
  exprs: Collection<Expr<BoolType>>,
) {
  out.writeInt(exprs.size)
  exprs.forEach { codec.write(out, it) }
}

private fun readExprs(input: DataInputStream, codec: DssExprCodec): List<Expr<BoolType>> =
  List(input.readInt()) { codec.read(input) }

private const val RECORD_ALL_PATHS = 1
private const val RECORD_PATH = 2

internal fun writeWitness(out: DataOutputStream, codec: DssExprCodec, witness: DssBlockWitness?) {
  out.writeBoolean(witness != null)
  if (witness == null) return
  writeInvariants(out, codec, witness.invariants)
  writeInvariants(out, codec, witness.errorFreeInvariants)
  out.writeInt(witness.violations.size)
  for (record in witness.violations) {
    when (record) {
      is DssAllPathsViolation -> {
        out.writeByte(RECORD_ALL_PATHS)
        out.writeInt(record.targets.size)
        for ((location, condition) in record.targets) {
          codec.writeLocation(out, location)
          codec.write(out, condition)
        }
      }
      is DssPathViolation -> {
        out.writeByte(RECORD_PATH)
        out.writeInt(record.edges.size)
        record.edges.forEach { codec.writeEdge(out, it) }
        out.writeBoolean(record.reachedReceived)
      }
    }
    codec.write(out, record.condition)
    out.writeInt(record.received.size)
    for ((sender, condition) in record.received) {
      writeString(out, sender)
      codec.write(out, condition)
    }
  }
  writeExprs(out, codec, witness.reported)
}

internal fun readWitness(input: DataInputStream, codec: DssExprCodec): DssBlockWitness? {
  if (!input.readBoolean()) return null
  val invariants = readInvariants(input, codec)
  val errorFreeInvariants = readInvariants(input, codec)
  val violations =
    List(input.readInt()) {
      val kind = input.readUnsignedByte()
      val targets =
        if (kind == RECORD_ALL_PATHS)
          List(input.readInt()) { codec.readLocation(input) to codec.read(input) }.toMap()
        else null
      val edges = if (kind == RECORD_PATH) List(input.readInt()) { codec.readEdge(input) } else null
      val reachedReceived = kind == RECORD_PATH && input.readBoolean()
      val condition = codec.read(input)
      val received = List(input.readInt()) { readString(input) to codec.read(input) }
      when (kind) {
        RECORD_ALL_PATHS -> DssAllPathsViolation(condition, targets!!, received)
        RECORD_PATH -> DssPathViolation(condition, edges!!, reachedReceived, received)
        else -> error("Unknown DSS violation record kind $kind")
      }
    }
  return DssBlockWitness(invariants, violations, readExprs(input, codec), errorFreeInvariants)
}

private fun writeInvariants(
  out: DataOutputStream,
  codec: DssExprCodec,
  invariants: Map<XcfaLocation, List<Expr<BoolType>>>?,
) {
  out.writeBoolean(invariants != null)
  if (invariants == null) return
  out.writeInt(invariants.size)
  for ((location, states) in invariants) {
    codec.writeLocation(out, location)
    writeExprs(out, codec, states)
  }
}

private fun readInvariants(
  input: DataInputStream,
  codec: DssExprCodec,
): Map<XcfaLocation, List<Expr<BoolType>>>? =
  if (input.readBoolean())
    List(input.readInt()) { codec.readLocation(input) to readExprs(input, codec) }.toMap()
  else null
