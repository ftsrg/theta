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

import com.google.common.base.Preconditions
import hu.bme.mit.theta.analysis.Prec
import hu.bme.mit.theta.analysis.expl.ExplPrec
import hu.bme.mit.theta.analysis.pred.PredPrec
import hu.bme.mit.theta.analysis.ptr.PtrPrec
import hu.bme.mit.theta.analysis.ptr.helperVarsIn
import hu.bme.mit.theta.analysis.utils.PrecCache
import hu.bme.mit.theta.common.logging.Logger
import hu.bme.mit.theta.common.logging.Logger.Level.INFO
import hu.bme.mit.theta.core.decl.ConstDecl
import hu.bme.mit.theta.core.decl.Decl
import hu.bme.mit.theta.core.decl.Decls
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.Type
import hu.bme.mit.theta.core.type.anytype.Dereference
import hu.bme.mit.theta.core.type.anytype.RefExpr
import hu.bme.mit.theta.core.type.anytype.Reference
import hu.bme.mit.theta.core.type.arraytype.ArrayExprs
import hu.bme.mit.theta.core.type.booltype.BoolExprs
import hu.bme.mit.theta.core.type.bvtype.BvExprs
import hu.bme.mit.theta.core.type.fptype.FpExprs
import hu.bme.mit.theta.core.type.functype.FuncType
import hu.bme.mit.theta.core.type.inttype.IntExprs
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.core.type.rattype.RatExprs
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CComplexType
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CArray
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CStruct
import hu.bme.mit.theta.solver.smtlib.dsl.gen.SMTLIBv2Lexer
import hu.bme.mit.theta.solver.smtlib.dsl.gen.SMTLIBv2Parser
import hu.bme.mit.theta.solver.smtlib.impl.generic.GenericSmtLibDeclTransformer
import hu.bme.mit.theta.solver.smtlib.impl.generic.GenericSmtLibSymbolTable
import hu.bme.mit.theta.solver.smtlib.impl.generic.GenericSmtLibTermTransformer
import hu.bme.mit.theta.solver.smtlib.impl.generic.GenericSmtLibTransformationManager
import hu.bme.mit.theta.solver.smtlib.impl.generic.SmtLibDereferenceDecls
import hu.bme.mit.theta.solver.smtlib.solver.SmtLibSolverException
import hu.bme.mit.theta.solver.smtlib.solver.model.SmtLibModel
import hu.bme.mit.theta.solver.smtlib.solver.parser.GeneralResponse
import hu.bme.mit.theta.solver.smtlib.solver.parser.PrecisionResponse
import hu.bme.mit.theta.solver.smtlib.solver.parser.ThrowExceptionErrorListener
import hu.bme.mit.theta.solver.smtlib.solver.transformer.SmtLibSymbolTable
import hu.bme.mit.theta.solver.smtlib.solver.transformer.SmtLibTransformationManager
import hu.bme.mit.theta.xcfa.analysis.XcfaPrec
import hu.bme.mit.theta.xcfa.cli.params.Domain
import hu.bme.mit.theta.xcfa.cli.params.Domain.*
import hu.bme.mit.theta.xcfa.cli.params.InitPrec
import hu.bme.mit.theta.xcfa.cli.params.XcfaConfig
import hu.bme.mit.theta.xcfa.cli.witnesstransformation.WitnessExplPrecSerializer
import hu.bme.mit.theta.xcfa.cli.witnesstransformation.WitnessPredPrecSerializer
import hu.bme.mit.theta.xcfa.model.XCFA
import hu.bme.mit.theta.xcfa.utils.asConstantBigInteger
import hu.bme.mit.theta.xcfa.utils.collectVars
import hu.bme.mit.theta.xcfa.utils.dereferences
import java.io.File
import java.nio.file.Files
import java.nio.file.StandardCopyOption.ATOMIC_MOVE
import java.nio.file.StandardCopyOption.REPLACE_EXISTING
import kotlin.reflect.KProperty
import org.antlr.v4.runtime.CharStreams
import org.antlr.v4.runtime.CommonTokenStream

enum class PrecReuseFormat(
  val explPrecSerializer: ExplPrecSerializer,
  val predPrecSerializer: PredPrecSerializer,
  val extension: String,
) {
  GENERIC(
    explPrecSerializer = GenericExplPrecSerializer(),
    predPrecSerializer = GenericPredPrecSerializer(),
    extension = "txt",
  ),
  WITNESS(
    explPrecSerializer = WitnessExplPrecSerializer(),
    predPrecSerializer = WitnessPredPrecSerializer(),
    extension = "yml",
  ),
}

enum class PrecSerializationMode {
  NEVER,
  LAST,
  CONTINUOUS,
}

object PrecReuse {
  private const val ERROR_MESSAGE = "Misconfigured WitnessPrecSerializer"

  private var emptyPrec: Prec by ThrowIfNullDelegate("$ERROR_MESSAGE - domain was not set")
  private var prec: Prec? = null
  private var serializer: ((PrecReuseFormat) -> PrecSerializer<*>) by
    ThrowIfNullDelegate("$ERROR_MESSAGE - domain was not set")

  fun setDomain(domain: Domain) {
    serializer =
      when (domain) {
        EXPL -> { format -> format.explPrecSerializer }
        PRED_BOOL,
        PRED_CART,
        PRED_SPLIT -> { format -> format.predPrecSerializer }
        else -> error("REUSE is not supported for the $domain domain.")
      }
    emptyPrec = domain.initPrec(XCFA("", emptySet()), InitPrec.EMPTY).unwrap()
  }

  fun load(precFilePath: String?, xcfa: XCFA, parseContext: ParseContext, logger: Logger) {
    precFilePath
      ?: return warnInitEmptyPrec(
        logger,
        "WARNING: Precision reuse selected, but no precision file specified. Use the --prec-file to provide the precision.",
      )

    val precFile =
      File(precFilePath).takeIf(File::exists)
        ?: return warnInitEmptyPrec(
          logger,
          "WARNING: Precision reuse selected, but provided precision file does not exist.",
        )

    val format =
      PrecReuseFormat.entries.firstOrNull { it.extension == precFile.extension }
        ?: return warnInitEmptyPrec(
          logger,
          "WARNING: Precision reuse selected, but provided precision file format not recognised.",
        )

    val input = precFile.readText()
    val derefs = xcfa.procedures.flatMap { it.edges }.flatMap { it.label.dereferences }
    val addressTypes = derefs.flatMap { listOf(it.array.type, it.offset.type) }.toSet()
    val vars =
      xcfa.collectVars() + parseContext.replacedVariables.keys + helperVarsIn(input, addressTypes)
    prec = serializer(format).parse(input, vars, parseContext, logger)
  }

  fun <P : Prec> get(): P =
    prec as? P ?: throw RuntimeException("$ERROR_MESSAGE - incompatible domains")

  fun write(
    outputFolder: File,
    config: XcfaConfig<*, *>,
    parseContext: ParseContext,
    logger: Logger,
  ) {
    config.outputConfig.precOutputConfig.format.forEach { format ->
      val outputFileName = "prec.${format.extension}"
      val outputFile = File(outputFolder, outputFileName)
      // Written in two steps, so that a killed verifier leaves no incomplete precision behind
      val temporaryFile = File(outputFolder, "$outputFileName.tmp").toPath()
      Files.writeString(
        temporaryFile,
        (PrecCache.get()?.unwrap() ?: emptyPrec).let {
          serializer(format).serialize(it, config, parseContext, logger)
        },
      )
      Files.move(temporaryFile, outputFile.toPath(), REPLACE_EXISTING, ATOMIC_MOVE)
    }
  }

  private fun warnInitEmptyPrec(logger: Logger, message: String) {
    prec = emptyPrec
    logger.writeln(INFO, "%s Proceeding with empty initial precision.", message)
  }
}

interface PrecSerializer<out P : Prec> {
  fun serialize(
    prec: Prec,
    config: XcfaConfig<*, *>,
    parseContext: ParseContext,
    logger: Logger,
  ): String

  fun parse(
    input: String,
    currentVars: Iterable<VarDecl<*>>,
    parseContext: ParseContext,
    logger: Logger,
  ): P
}

interface ExplPrecSerializer : PrecSerializer<ExplPrec>

interface PredPrecSerializer : PrecSerializer<PredPrec>

class GenericExplPrecSerializer : ExplPrecSerializer {
  override fun serialize(
    prec: Prec,
    config: XcfaConfig<*, *>,
    parseContext: ParseContext,
    logger: Logger,
  ) =
    "*:\n" +
      prec.usedVars
        .joinToString(separator = "\n") { it.name }
        .also {
          logger.writeln(INFO, "FinalPrecisionsUsed: ${prec.usedVars.size}")
          logger.writeln(INFO, "FinalPrecisionsExported: ${prec.usedVars.size}")
        }

  override fun parse(
    input: String,
    currentVars: Iterable<VarDecl<*>>,
    parseContext: ParseContext,
    logger: Logger,
  ): ExplPrec {
    val varNames = removeScopes(input).split(Regex("\\s+")).filter { it.isNotEmpty() }
    val vars =
      currentVars
        .filter { varNames.contains(it.name) }
        .flatMap { ExprUtils.getVars(it.ref.replaceVariables(parseContext)) }

    logger.writeln(INFO, "InitialPrecisionsFound: ${varNames.size}")
    logger.writeln(INFO, "InitialPrecisionsUsed: ${vars.size}")

    return ExplPrec.of(vars)
  }
}

class GenericPredPrecSerializer : PredPrecSerializer {
  override fun serialize(
    prec: Prec,
    config: XcfaConfig<*, *>,
    parseContext: ParseContext,
    logger: Logger,
  ): String {
    val symbolTable = PrecSmtLibSymbolTable()
    val transformationManager = GenericSmtLibTransformationManager(symbolTable)
    val declTransformer = PrecSmtLibDeclTransformer(transformationManager, symbolTable)

    val quotedVarLookup = prec.usedVars.associateWith { Decls.Const(it.toSymbol(), it.type) }

    val varDecls = quotedVarLookup.values.map { declTransformer.toDeclaration(it) }

    val preds = (prec as PredPrec).preds.map { ExprUtils.changeDecls(it, quotedVarLookup) }
    val predicates =
      preds.mapNotNull {
        try {
          transformationManager.toTerm(it)
        } catch (e: Exception) {
          logger.writeln(
            INFO,
            "WARNING: Couldn't serialize precision predicate, skipping it (%s)",
            e.message,
          )
          null
        }
      }
    val joinedPreds = predicates.joinToString(separator = "\n") { "(assert $it)" }

    // The deref functions get their names when the predicates are transformed
    val derefDecls =
      preds
        .flatMap(SmtLibDereferenceDecls::collect)
        .distinct()
        .filter(symbolTable::definesConst)
        .map(symbolTable::getDeclaration)
    val decls = (varDecls + derefDecls).joinToString(separator = "\n")

    logger.writeln(INFO, "FinalPrecisionsUsed: ${prec.preds.size}")
    logger.writeln(INFO, "FinalPrecisionsExported: ${predicates.size}")

    return (if (decls.isNotEmpty()) "$decls\n\n" else "") + "*:\n$joinedPreds"
  }

  override fun parse(
    input: String,
    currentVars: Iterable<VarDecl<*>>,
    parseContext: ParseContext,
    logger: Logger,
  ): PredPrec {
    val symbolTable = PrecSmtLibSymbolTable()
    val termTransformer = GenericSmtLibTermTransformer(symbolTable)

    val savedPrec = parseResponse(removeScopes(input))
    val funDecls = savedPrec.funDeclarations

    funDecls.forEach { (name, def) ->
      val params = def.get1().map(::transformSort)
      val result = transformSort(def.get2())
      val decl =
        if (name.startsWith("deref_") && params.size == 3)
          SmtLibDereferenceDecls.funcDecl(params[0], params[1], result)
        else Decls.Const(name, params.foldRight(result) { param, type -> FuncType.of(param, type) })
      symbolTable.put(decl, name, def.get3())
    }

    val varLookup =
      funDecls.keys
        .associateBy(symbolTable::getConst) { name ->
          val type = symbolTable.getConst(name).type
          currentVars.find { it.toSymbol() == name && it.type == type }
        }
        .filterValues { it != null }

    val preds =
      savedPrec.terms.mapNotNull { t ->
        try {
          var expr = termTransformer.toExpr(t, BoolExprs.Bool(), SmtLibModel(emptyMap()))
          expr = ExprUtils.changeDecls(expr, varLookup)
          check(ExprUtils.getConstants(expr).isEmpty()) { "unknown variable" }
          ExprUtils.simplify(expr.replaceVariables(parseContext))
        } catch (e: Exception) {
          logger.writeln(
            INFO,
            "WARNING: Couldn't parse initial precision %s, skipping it (%s)",
            t,
            e.message,
          )
          null
        }
      }

    logger.writeln(INFO, "InitialPrecisionsFound: ${savedPrec.terms.size}")
    logger.writeln(INFO, "InitialPrecisionsUsed: ${preds.size}")

    return PredPrec.of(preds)
  }
}

/** Applies the replacements of the passes to an expression over the C variables. */
@Suppress("UNCHECKED_CAST")
fun <T : Type> Expr<T>.replaceVariables(parseContext: ParseContext): Expr<T> =
  when (this) {
    is RefExpr<T> ->
      (parseContext.replacedVariables[decl as VarDecl<*>] as Expr<T>?)?.replaceVariables(
        parseContext
      ) ?: this
    // the analysis sets the index in each state, starting from 0
    is Dereference<*, *, T> -> withUniquenessExpr(Int(0)).map { it.replaceVariables(parseContext) }
    is Reference<*, *> -> {
      val target = expr.replaceVariables(parseContext)
      val type = CComplexType.getType(expr, parseContext)
      when {
        type is CArray || type is CStruct -> target // its value is its address
        target is Dereference<*, *, *> && target.offset.asConstantBigInteger()?.signum() == 0 ->
          target.array
        else -> throw UnsupportedOperationException("No address known for $expr")
      }
        as Expr<T>
    }
    else -> map { it.replaceVariables(parseContext) }
  }

fun Prec.unwrap(): Prec =
  when (this) {
    is XcfaPrec<*> -> this.p.unwrap()
    is PtrPrec<*> -> this.innerPrec.unwrap()
    is ExplPrec,
    is PredPrec -> this
    else -> error("Precision serialization is not supported for ${this::class}.")
  }

class PrecSmtLibSymbolTable : GenericSmtLibSymbolTable() {
  override fun put(constDecl: ConstDecl<*>, symbol: String, declaration: String) {
    Preconditions.checkState(!constToSymbol.containsKey(constDecl), "Constant not found.")
    constToSymbol[constDecl] = symbol
    constToDeclaration[constDecl] = declaration
  }

  override fun definesSymbol(symbol: String) = constToSymbol.inverse().containsKey(symbol)
}

class PrecSmtLibDeclTransformer(
  transformer: SmtLibTransformationManager,
  symbolTable: SmtLibSymbolTable,
) : GenericSmtLibDeclTransformer(transformer, symbolTable) {

  override fun symbolNameFor(decl: Decl<*>): String {
    return decl.name
  }
}

private fun Decl<*>.toSymbol() = GenericSmtLibSymbolTable.encodeSymbol(name)

private fun transformSort(ctx: SMTLIBv2Parser.SortContext): Type {
  val name = ctx.identifier().symbol().text
  return when (name) {
    "Int" -> IntExprs.Int()
    "Bool" -> BoolExprs.Bool()
    "Real" -> RatExprs.Rat()
    "BitVec" -> {
      assert(ctx.identifier().index().size == 1)
      BvExprs.BvType(ctx.identifier().index()[0].text.toInt())
    }

    "Array" -> {
      assert(ctx.sort().size == 2)
      ArrayExprs.Array(transformSort(ctx.sort()[0]), transformSort(ctx.sort()[1]))
    }

    "FloatingPoint" -> {
      assert(ctx.identifier().index().size == 2)
      FpExprs.FpType(ctx.identifier().index(0).text.toInt(), ctx.identifier().index(1).text.toInt())
    }

    else -> throw UnsupportedOperationException()
  }
}

private fun parseResponse(input: String): PrecisionResponse {
  try {
    val lexer = SMTLIBv2Lexer(CharStreams.fromString(input))
    val parser = SMTLIBv2Parser(CommonTokenStream(lexer))
    lexer.removeErrorListeners()
    lexer.addErrorListener(ThrowExceptionErrorListener())
    parser.removeErrorListeners()
    parser.addErrorListener(ThrowExceptionErrorListener())

    val response = GeneralResponse.fromContext(parser.response())
    if (response.isError) {
      throw SmtLibSolverException(response.reason)
    } else if (!(response.isSpecific && response.asSpecific().isPrecisionResponse)) {
      throw RuntimeException("Unable to parse precision")
    }
    return response.asSpecific().asPrecisionResponse()
  } catch (e: Exception) {
    throw SmtLibSolverException("Could not parse solver output: $input", e)
  }
}

fun removeScopes(input: String) =
  input
    .lines()
    .filter { line -> line.trim().let { it.isNotEmpty() && ':' != it.last() } }
    .joinToString("\n")

class ThrowIfNullDelegate<T, P>(private val errorMessage: String) {
  var value: P? = null

  operator fun getValue(thisRef: T?, property: KProperty<*>): P {
    return value ?: throw NullPointerException("$errorMessage: ${property.name} is null")
  }

  operator fun setValue(thisRef: T?, property: KProperty<*>, value: P) {
    this.value = value
  }
}
