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
package hu.bme.mit.theta.xcfa.cli.utils

import hu.bme.mit.theta.analysis.Prec
import hu.bme.mit.theta.analysis.expl.ExplPrec
import hu.bme.mit.theta.analysis.pred.PredPrec
import hu.bme.mit.theta.c2xcfa.getXcfaFromC
import hu.bme.mit.theta.common.logging.NullLogger
import hu.bme.mit.theta.core.type.anytype.Dereference
import hu.bme.mit.theta.core.type.inttype.IntExprs.Eq
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.core.type.inttype.IntLitExpr
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.core.utils.StmtUtils
import hu.bme.mit.theta.core.utils.TypeUtils.cast
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.xcfa.ErrorDetection
import hu.bme.mit.theta.xcfa.XcfaProperty
import hu.bme.mit.theta.xcfa.analysis.XcfaAction
import hu.bme.mit.theta.xcfa.cli.params.Domain
import hu.bme.mit.theta.xcfa.cli.params.SpecBackendConfig
import hu.bme.mit.theta.xcfa.cli.params.SpecFrontendConfig
import hu.bme.mit.theta.xcfa.cli.params.XcfaConfig
import hu.bme.mit.theta.xcfa.cli.witnesstransformation.WitnessExplPrecSerializer
import hu.bme.mit.theta.xcfa.cli.witnesstransformation.WitnessPredPrecSerializer
import hu.bme.mit.theta.xcfa.utils.collectVars
import java.io.File
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir

/** Imported precisions refer to the C program, not to the program that the passes produce. */
class PrecisionImportTest {

  private val program =
    """
    extern int nondet(void);
    extern void reach_error(void);
    struct pair { int f; int g; };
    int main(void) {
      const int n = 5;
      int x = nondet();
      int y = nondet();
      int *q = &y;
      int a[2];
      struct pair s;
      s.g = nondet();
      while (nondet()) {
        int b[2];
        struct pair t;
        a[x] = x; b[x] = x; t.g = x;
        x = x + n;
        *q = a[x] + b[x] + s.g + t.g;
      }
      if (x + y + s.g == 7) reach_error();
      return 0;
    }
    """

  private val parseContext = ParseContext()
  private val logger = NullLogger.getInstance()
  private val xcfa by lazy {
    val property = XcfaProperty(ErrorDetection.ERROR_LOCATION)
    getXcfaFromC(program.byteInputStream(), parseContext, false, property, logger).first
  }
  private val vars by lazy { xcfa.collectVars() + parseContext.replacedVariables.keys }

  private fun yaml(type: String, value: String) =
    """
    - entry_type: 'precision_set'
      metadata:
        format_version: '2.1'
        uuid: '00000000-0000-0000-0000-000000000000'
        creation_time: '2026-01-01T00:00:00Z'
        producer: { name: 'test', version: '1' }
        task:
          input_files: [ 'test.c' ]
          input_file_hashes: { 'test.c': '0' }
          specification: 'G ! call(reach_error())'
          data_model: 'ILP32'
          language: 'C'
      content:
      - precision:
          format: 'c_expression'
          scope: { type: 'function', function_name: 'main' }
          type: '$type'
          values: [ '$value' ]
    """
      .trimIndent()

  private fun predicates(value: String) =
    (WitnessPredPrecSerializer().parse(yaml("predicates", value), vars, parseContext, logger)
        as PredPrec)
      .preds

  private fun variables(value: String) =
    (WitnessExplPrecSerializer().parse(yaml("memory_locations", value), vars, parseContext, logger)
        as ExplPrec)
      .vars
      .map { it.name }

  @Test
  fun constantsAreReplacedByTheirValue() {
    val pred = predicates("x < n").single()
    assertEquals(listOf("main::x"), ExprUtils.getVars(pred).map { it.name })
    assertTrue(pred.ops.any { it is IntLitExpr }) { "$pred" }
  }

  @Test
  fun variablesInMemoryAreDereferenced() {
    val pred = predicates("y == 3").single()
    assertTrue(pred.ops.any { it is Dereference<*, *, *> }) { "$pred" }
  }

  @Test
  fun memoryCellsKeepTheirNameInC() {
    for (value in listOf("(((long long)y) == 3LL)", "(((long long)a[1]) == 3LL)")) {
      val prec = PredPrec.of(predicates(value))
      val config = XcfaConfig<SpecFrontendConfig, SpecBackendConfig>()
      val exported = WitnessPredPrecSerializer().serialize(prec, config, parseContext, logger)
      assertTrue(value in exported) { exported }
    }
  }

  @Test
  fun predicatesAreExportedAtTheLoopsThatSeeTheirVariables() {
    val program =
      """
      extern int nondet(void);
      int main(void) {
        int x = nondet();
        while (nondet()) {
          x = x + 1;
          for (int i = nondet(); i < 3; i++) {
            int y = i;
            do { y = y + nondet(); } while (nondet());
            if (y == i) i++;
          }
        }
        return x;
      }"""
    val parseContext = ParseContext()
    val property = XcfaProperty(ErrorDetection.ERROR_LOCATION)
    val xcfa = getXcfaFromC(program.byteInputStream(), parseContext, false, property, logger).first

    val linesOfLoops =
      listOf("::x", "::y").map { name ->
        val it = xcfa.collectVars().single { it.name.endsWith(name) }
        val prec = PredPrec.of(Eq(cast(it.ref, Int()), Int(1)))
        val config = XcfaConfig<SpecFrontendConfig, SpecBackendConfig>()
        val exported = WitnessPredPrecSerializer().serialize(prec, config, parseContext, logger)
        Regex("type: 'loop_location'\\s+location:\\s+(?:file_name: .*\\s+)?line: (\\d+)")
          .findAll(exported)
          .map { match -> match.groupValues[1].toInt() }
          .sorted()
          .map { line -> program.lines()[line - 1].trim().substringBefore(" ") }
          .toList()
      }
    assertEquals(listOf(listOf("while", "for", "do"), listOf("do")), linesOfLoops)
  }

  @Test
  fun predicatesAreExportedAtTheHeadsOfGotoLoops() {
    val program =
      """
      extern int nondet(void);
      int x;
      int main(void) {
        int live = nondet();
        int dead = nondet();
        goto entry;
        head: x = x + live;
        dead = x;
        if (nondet()) goto skip;
        x = x + dead;
        skip: x = x + 3;
        entry: ;
        if (nondet()) goto head;
        end: return x;
      }"""
    val parseContext = ParseContext()
    val property = XcfaProperty(ErrorDetection.ERROR_LOCATION)
    val xcfa = getXcfaFromC(program.byteInputStream(), parseContext, false, property, logger).first
    val linesOfPredicates =
      listOf("x", "main::live", "main::dead").map { name ->
        val variable = xcfa.collectVars().single { it.name == name }
        val prec = PredPrec.of(Eq(cast(variable.ref, Int()), Int(1)))
        val config = XcfaConfig<SpecFrontendConfig, SpecBackendConfig>()
        val exported = WitnessPredPrecSerializer().serialize(prec, config, parseContext, logger)
        val line = Regex("type: 'location'\\s+location:\\s+(?:file_name: .*\\s+)?line: (\\d+)")
        program.lines()[line.findAll(exported).single().groupValues[1].toInt() - 1].trim()
      }
    // a predicate that matters at no loop is exported in the scope of its variable
    val head = "if (nondet()) goto head;"
    assertEquals(listOf(head, head, "goto entry;"), linesOfPredicates)
  }

  @Test
  fun unknownVariablesAreSkipped() {
    assertTrue(predicates("unknown == 3").isEmpty())
  }

  @Test
  fun memoryLocationsOfVariables() {
    assertEquals(listOf("main::x"), variables("&x"))
    assertEquals(variables("&a"), variables("&a[1]"))
    assertEquals(variables("&s"), variables("&s.g"))
    assertEquals(1, variables("&b[1]").size)
    assertEquals(variables("&b"), variables("&b[1]"))
  }

  @Test
  fun genericFormatRestoresAllVariables(@TempDir folder: File) {
    val edges = xcfa.procedures.flatMap { it.edges }
    val constants = parseContext.replacedVariables.keys
    val used = edges.flatMap { StmtUtils.getVars(XcfaAction(0, it).stmts) } - constants
    assertTrue(setOf("__idx_0", "__o_0").all { name -> used.any { it.name == name } })

    val preds = used.filter { it.type == Int() }.map { Eq(cast(it.ref, Int()), Int(1)) }
    for ((domain, prec) in
      listOf(Domain.EXPL to ExplPrec.of(used), Domain.PRED_BOOL to PredPrec.of(preds))) {
      PrecReuse.setDomain(domain)
      val config = XcfaConfig<SpecFrontendConfig, SpecBackendConfig>()
      val serializers = PrecReuseFormat.GENERIC
      val serializer =
        if (prec is ExplPrec) serializers.explPrecSerializer else serializers.predPrecSerializer
      val file = File(folder, "prec.txt")
      file.writeText(serializer.serialize(prec, config, parseContext, logger))
      PrecReuse.load(file.path, xcfa, parseContext, logger)
      assertEquals(prec, PrecReuse.get<Prec>())
    }
  }
}
