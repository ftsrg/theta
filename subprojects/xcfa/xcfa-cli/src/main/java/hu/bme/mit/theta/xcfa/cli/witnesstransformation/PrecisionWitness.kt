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

package hu.bme.mit.theta.xcfa.cli.witnesstransformation

import hu.bme.mit.theta.analysis.Prec
import hu.bme.mit.theta.analysis.expl.ExplPrec
import hu.bme.mit.theta.analysis.pred.PredPrec
import hu.bme.mit.theta.c2xcfa.getBoolExpressionFromC
import hu.bme.mit.theta.c2xcfa.getExpressionFromC
import hu.bme.mit.theta.common.logging.Logger
import hu.bme.mit.theta.common.logging.Logger.Level.INFO
import hu.bme.mit.theta.core.decl.Decls.Var
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.Type
import hu.bme.mit.theta.core.type.anytype.Dereference
import hu.bme.mit.theta.core.type.anytype.RefExpr
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.SourcePosition
import hu.bme.mit.theta.frontend.VariableScope
import hu.bme.mit.theta.frontend.transformation.model.statements.CGotoLoop
import hu.bme.mit.theta.frontend.transformation.model.statements.CLoop
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CComplexType
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CArray
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CStruct
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.ObjectLayout
import hu.bme.mit.theta.xcfa.ExactCPrinter
import hu.bme.mit.theta.xcfa.cli.params.CFrontendConfig
import hu.bme.mit.theta.xcfa.cli.params.XcfaConfig
import hu.bme.mit.theta.xcfa.cli.utils.ExplPrecSerializer
import hu.bme.mit.theta.xcfa.cli.utils.PredPrecSerializer
import hu.bme.mit.theta.xcfa.cli.utils.YamlWitnessWriter
import hu.bme.mit.theta.xcfa.cli.utils.replaceVariables
import hu.bme.mit.theta.xcfa.cli.utils.toLocation
import hu.bme.mit.theta.xcfa.utils.asConstantBigInteger
import hu.bme.mit.theta.xcfa.witnesses.*
import java.io.File
import kotlin.collections.LinkedHashMap
import kotlin.jvm.optionals.getOrDefault
import kotlin.jvm.optionals.getOrNull
import kotlinx.serialization.builtins.ListSerializer
import kotlinx.serialization.encodeToString

class WitnessPredPrecSerializer : PredPrecSerializer {
  override fun serialize(
    prec: Prec,
    config: XcfaConfig<*, *>,
    parseContext: ParseContext,
    logger: Logger,
  ): String {
    val cells = NamedCells(parseContext)
    val preds = (prec as PredPrec).preds.associateWith { cells.restoreIn(it) }
    val precVars =
      preds.values.flatMap(ExprUtils::getVars).toSet().filterNot { it.isInternal(parseContext) }
    val varScopes = precVars.withScope(config, parseContext)
    val printer = ExactCPrinter(precVars.associateWith { it.cName(parseContext) }, parseContext)
    val scopedPreds = LinkedHashMap<PrecisionScope, LinkedHashSet<String>>()

    fun export(pred: Expr<BoolType>): Boolean {
      val vars = ExprUtils.getVars(pred)
      if (vars.any { it.isInternal(parseContext) }) return false
      val scope =
        vars.associateWith { varScopes.getValue(it) }.entries.reduceUntilNull(::merge)?.value
      val value = scope?.let { printer.print(pred) } ?: return false
      for (loopOrScope in scope.loops(vars, config, parseContext).ifEmpty { listOf(scope) }) {
        scopedPreds.getOrPut(loopOrScope) { LinkedHashSet() }.add(value)
      }
      return true
    }

    for ((original, pred) in preds) {
      // the atoms may have a scope or an exact C expression where the whole predicate has none
      if (!export(pred) && ExprUtils.getAtoms(pred).count(::export) == 0) {
        logger.writeln(
          INFO,
          "WARNING: Couldn't serialize precision predicate %s, skipping it (no scope or no exact C expression)",
          original,
        )
      }
    }

    val contents =
      scopedPreds.map { (scope, values) ->
        ContentItem(
          precision =
            Precision(Format.C_EXPRESSION, scope, PrecisionType.PREDICATE, values.toList())
        )
      }

    val witness =
      YamlWitness(
        entryType = EntryType.PRECISION,
        metadata = getMetadata(config),
        content = contents,
      )

    logger.writeln(INFO, "FinalPrecisionsUsed: ${prec.preds.size}")
    logger.writeln(
      INFO,
      "FinalPrecisionsExported: ${contents.mapNotNull { it.precision }.sumOf { it.values.size }}",
    )

    return WitnessYamlConfig.encodeToString(listOf(witness))
  }

  override fun parse(
    input: String,
    currentVars: Iterable<VarDecl<*>>,
    parseContext: ParseContext,
    logger: Logger,
  ): PredPrec {
    if ("" == input) return PredPrec.of()

    val witness =
      WitnessYamlConfig.decodeFromString(ListSerializer(YamlWitness.serializer()), input)[0]
    val predicates =
      witness.content.mapNotNull { it.precision }.filter { it.type == PrecisionType.PREDICATE }
    val predSet =
      predicates.flatMap {
        val vars = currentVars.filterInScope(it.scope, parseContext)
        it.values.mapNotNull { value ->
          try {
            val expr = getBoolExpressionFromC(value, parseContext, false, false, logger, vars)
            ExprUtils.simplify(expr.replaceVariables(parseContext))
          } catch (e: RuntimeException) {
            logger.writeln(
              INFO,
              "WARNING: Couldn't parse initial precision %s, skipping it (%s)",
              value,
              e.message,
            )
            null
          }
        }
      }

    logger.writeln(INFO, "InitialPrecisionsFound: ${predicates.sumOf { it.values.size }}")
    logger.writeln(INFO, "InitialPrecisionsUsed: ${predSet.size}")

    return PredPrec.of(predSet)
  }
}

/** Restores the C variables and array elements that [replaceVariables] turns into memory cells. */
private class NamedCells(private val parseContext: ParseContext) {
  private val elements = mutableMapOf<String, VarDecl<*>>()
  private val objects: Map<Expr<*>, VarDecl<*>> =
    parseContext.replacedVariables.keys
      .filterNot { it.isInternal(parseContext) }
      .mapNotNull { variable -> address(variable)?.let { it to variable } }
      .toMap()

  private fun address(variable: VarDecl<*>): Expr<*>? {
    val value = variable.ref.replaceVariables(parseContext)
    return when (variable.cType) {
      is CArray -> value
      is CStruct -> null
      else ->
        (value as? Dereference<*, *, *>)
          ?.takeIf { it.offset.asConstantBigInteger()?.signum() == 0 }
          ?.array
    }
  }

  private val VarDecl<*>.cType
    get() = CComplexType.getType(ref, parseContext)

  @Suppress("UNCHECKED_CAST")
  fun <T : Type> restoreIn(expr: Expr<T>): Expr<T> =
    (expr as? Dereference<*, *, T>)?.let { nameOf(it)?.ref as Expr<T>? }
      ?: expr.map { restoreIn(it) }

  private fun nameOf(cell: Dereference<*, *, *>): VarDecl<*>? {
    val variable =
      objects[cell.array]
        ?: ((cell.array as? RefExpr<*>)?.decl as? VarDecl<*>)?.takeIf {
          it.cType is CArray && !it.isInternal(parseContext)
        }
    val index = cell.offset.asConstantBigInteger()
    val type = variable?.cType
    return when {
      variable == null || index == null -> null
      type is CArray -> element(variable, type, index.toInt()).takeIf { it?.type == cell.type }
      else -> variable.takeIf { index.signum() == 0 && it.type == cell.type }
    }
  }

  private fun element(array: VarDecl<*>, type: CArray, index: Int): VarDecl<*>? {
    val size = ObjectLayout.constantDimension(type) ?: return null
    if (index !in 0..<size || parseContext.memoryModel.byteAddressed()) return null
    return elements.getOrPut("${array.name}[$index]") {
      Var("${array.name}[$index]", type.embeddedType.smtType).also {
        val metadata = parseContext.metadata
        metadata.create(it.name, "cName", "${array.cName(parseContext)}[$index]")
        metadata.create(it.ref, "cType", type.embeddedType)
        array.scope(parseContext)?.let { scope -> metadata.create(it.name, "scope", scope) }
      }
    }
  }
}

class WitnessExplPrecSerializer : ExplPrecSerializer {
  override fun serialize(
    prec: Prec,
    config: XcfaConfig<*, *>,
    parseContext: ParseContext,
    logger: Logger,
  ): String {
    val procedureVars =
      (prec as ExplPrec)
        .vars
        .filterNot { it.isInternal(parseContext) }
        .withScope(config, parseContext)
        .groupByValue()

    val contents =
      procedureVars.map { (scope, vars) ->
        val values = vars.map { "&" + it.cName(parseContext) }
        ContentItem(
          precision = Precision(Format.C_EXPRESSION, scope, PrecisionType.EXPLICIT, values)
        )
      }

    val witness =
      YamlWitness(
        entryType = EntryType.PRECISION,
        metadata = getMetadata(config),
        content = contents,
      )

    logger.writeln(INFO, "FinalPrecisionsUsed: ${prec.vars.size}")
    logger.writeln(
      INFO,
      "FinalPrecisionsExported: ${contents.mapNotNull { it.precision }.sumOf { it.values.size }}",
    )

    return WitnessYamlConfig.encodeToString(listOf(witness))
  }

  override fun parse(
    input: String,
    currentVars: Iterable<VarDecl<*>>,
    parseContext: ParseContext,
    logger: Logger,
  ): ExplPrec {
    if ("" == input) return ExplPrec.empty()

    val witness =
      WitnessYamlConfig.decodeFromString(ListSerializer(YamlWitness.serializer()), input)[0]
    val variables =
      witness.content.mapNotNull { it.precision }.filter { it.type == PrecisionType.EXPLICIT }
    val varSet =
      variables.flatMap {
        val vars = currentVars.filterInScope(it.scope, parseContext)
        it.values.flatMap { value ->
          try {
            val expr = getExpressionFromC(value, parseContext, false, false, logger, vars)
            ExprUtils.getVars(expr).flatMap {
              ExprUtils.getVars(it.ref.replaceVariables(parseContext))
            }
          } catch (e: RuntimeException) {
            logger.writeln(
              INFO,
              "WARNING: Couldn't parse initial precision %n, skipping it (%s)",
              value,
              e.message,
            )
            emptySet()
          }
        }
      }

    logger.writeln(INFO, "InitialPrecisionsFound: ${variables.sumOf { it.values.size }}")
    logger.writeln(INFO, "InitialPrecisionsUsed: ${varSet.size}")

    return ExplPrec.of(varSet)
  }
}

private fun Collection<VarDecl<*>>.withScope(config: XcfaConfig<*, *>, parseContext: ParseContext) =
  this.associateWith {
    val functionName = it.name.substringBefore("::", "")
    val scope = it.scope(parseContext)
    when {
      functionName.isEmpty() -> PrecisionScope(PrecisionScopeType.GLOBAL)
      scope == null -> // a parameter
      PrecisionScope(PrecisionScopeType.FUNCTION, functionName = functionName)
      else ->
        PrecisionScope(
          if (scope.loop) PrecisionScopeType.LOOP_LOCATION else PrecisionScopeType.LOCATION,
          location =
            Location(
              fileName = config.inputConfig.input?.name,
              line = scope.start.line,
              column = scope.start.column + 1,
              function = functionName,
            ),
        )
    }
  }

/**
 * The loops at which the names of [vars] refer to these variables. Other tools only use predicates
 * at loop heads, but they find these in a wider scope than that of a local variable themselves,
 * unless the loops consist of `goto` statements.
 */
private fun PrecisionScope.loops(
  vars: Collection<VarDecl<*>>,
  config: XcfaConfig<*, *>,
  parseContext: ParseContext,
): List<PrecisionScope> {
  val function = functionName ?: location?.function
  val loops = parseContext.loops.filterKeys { function == null || it == function }
  if (location == null && loops.values.flatten().none { it is CGotoLoop }) return emptyList()

  // the elements of an array are visible where the array is
  fun VarDecl<*>.isVisibleAt(loop: CLoop): Boolean =
    loop.variablesAtGuard[cName(parseContext).substringBefore("[")]?.name ==
      name.substringBefore("[")

  return loops.flatMap { (functionName, loopsOfFunction) ->
    loopsOfFunction
      .filter { loop -> vars.all { it.isVisibleAt(loop) } }
      .mapNotNull { loop ->
        val type =
          if (loop is CGotoLoop) PrecisionScopeType.LOCATION else PrecisionScopeType.LOOP_LOCATION
        loop.toLocation(config.inputConfig.input?.name, functionName)?.let {
          PrecisionScope(type, location = it)
        }
      }
  }
}

/** The scope of a local variable, or null for parameters and global variables. */
private fun VarDecl<*>.scope(parseContext: ParseContext): VariableScope? =
  parseContext.metadata.getMetadataValue(this.name, "scope").getOrNull() as? VariableScope

fun VarDecl<*>.isInternal(parseContext: ParseContext): Boolean =
  parseContext.metadata.getMetadataValue(this.name, "cName").isEmpty

private fun VarDecl<*>.cName(parseContext: ParseContext): String =
  parseContext.metadata.getMetadataValue(this.name, "cName").get() as String

private fun getMetadata(config: XcfaConfig<*, *>): Metadata =
  YamlWitnessWriter()
    .getMetadata(
      config.inputConfig.input ?: File("unknown"),
      config.inputConfig.property.inputProperty.ltl(Unit),
      (config.frontendConfig.specConfig as? CFrontendConfig)?.architecture,
      formatVersion = "2.2",
    )

/** The variables that the names in an expression with the given [scope] refer to. */
fun Iterable<VarDecl<*>>.filterInScope(
  scope: PrecisionScope,
  parseContext: ParseContext,
): List<VarDecl<*>> =
  filterInScope(scope.functionName ?: scope.location?.function, scope.location, parseContext)

/** The variables that the names in an expression at [location] of [function] refer to. */
fun Iterable<VarDecl<*>>.filterInScope(
  function: String?,
  location: Location?,
  parseContext: ParseContext,
): List<VarDecl<*>> {
  val functionName =
    function
      ?: location
        ?.let { firstOrNull { decl -> decl.scope(parseContext)?.contains(it) == true } }
        ?.name
        ?.substringBefore("::")

  // files may refer to variables that are not in scope, so these are only less preferred
  fun preference(varDecl: VarDecl<*>): Int {
    val range = varDecl.scope(parseContext)
    return when {
      "::" !in varDecl.name -> 2
      !varDecl.name.startsWith("$functionName::") -> 0
      location == null || range == null || location in range -> 3
      else -> 1
    }
  }

  return groupBy { parseContext.metadata.getMetadataValue(it.name, "cName").getOrDefault(it.name) }
    .values
    .map { vars ->
      vars.asReversed().maxWith(compareBy({ preference(it) }, { it.name.split("::").size }))
    }
}

/** Without a column, [location] can be anywhere on its line. */
private operator fun VariableScope.contains(location: Location): Boolean {
  val order = compareBy(SourcePosition::line, SourcePosition::column)
  val first = SourcePosition(location.line, location.column?.minus(1) ?: 0)
  val last = SourcePosition(location.line, location.column?.minus(1) ?: Int.MAX_VALUE)
  return order.compare(start, last) <= 0 && order.compare(first, end) <= 0
}

private fun merge(
  lhs: Map.Entry<VarDecl<*>, PrecisionScope>,
  rhs: Map.Entry<VarDecl<*>, PrecisionScope>,
): Map.Entry<VarDecl<*>, PrecisionScope>? {
  val (tighter, wider) = if (lhs.value.type > rhs.value.type) Pair(lhs, rhs) else Pair(rhs, lhs)

  return when (wider.value.type) {
    PrecisionScopeType.GLOBAL -> tighter
    PrecisionScopeType.FUNCTION -> { // tighter is at least FUNCTION scope
      tighter.takeIf { wider.value.functionName == tighter.value.functionName }
    }
    else -> { // both are (LOOP_)LOCATION scope
      fun block(entry: Map.Entry<VarDecl<*>, PrecisionScope>) =
        entry.key.name.substringBeforeLast("::") + "::"

      // the outer variable has to be in scope where the scope of the inner one starts
      val (outer, inner) =
        listOf(lhs, rhs).sortedWith(compareBy({ it.value.location }, { block(it).length }))
      inner.takeIf { block(inner).startsWith(block(outer)) }
    }
  }
}

fun <K, V> Map<K, V?>.groupByValue(): Map<V, List<K>> {
  val destination = LinkedHashMap<V, MutableList<K>>()
  for ((key, value) in this) {
    if (value == null) continue
    val list = destination.getOrPut(value) { mutableListOf() }
    list.add(key)
  }
  return destination
}

inline fun <S, T : S> Iterable<T>.reduceUntilNull(operation: (S, T) -> S?): S? {
  val iterator = this.iterator()
  if (!iterator.hasNext()) return null
  var accumulator: S? = iterator.next()
  while (accumulator != null && iterator.hasNext()) {
    accumulator = operation(accumulator, iterator.next())
  }
  return accumulator
}
