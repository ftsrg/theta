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

import com.charleskorn.kaml.*
import hu.bme.mit.theta.btor2.frontend.dsl.gen.Btor2Lexer
import hu.bme.mit.theta.btor2.frontend.dsl.gen.Btor2Parser
import hu.bme.mit.theta.btor2xcfa.Btor2XcfaBuilder
import hu.bme.mit.theta.c2xcfa.getXcfaFromC
import hu.bme.mit.theta.cfa.CFA
import hu.bme.mit.theta.cfa.dsl.CfaDslManager
import hu.bme.mit.theta.common.logging.Logger
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.RequiresByteAddressedMemoryException
import hu.bme.mit.theta.frontend.chc.ChcFrontend
import hu.bme.mit.theta.frontend.litmus2xcfa.LitmusInterpreter
import hu.bme.mit.theta.frontend.svlib.SvLibFrontend
import hu.bme.mit.theta.frontend.transformation.ArchitectureConfig
import hu.bme.mit.theta.frontend.transformation.grammar.preprocess.ArithmeticTrait
import hu.bme.mit.theta.frontend.visitors.Btor2Visitor
import hu.bme.mit.theta.llvm2xcfa.ArithmeticType
import hu.bme.mit.theta.llvm2xcfa.XcfaUtils
import hu.bme.mit.theta.xcfa.ErrorDetection
import hu.bme.mit.theta.xcfa.XcfaProperty
import hu.bme.mit.theta.xcfa.cli.params.*
import hu.bme.mit.theta.xcfa.cli.witnesstransformation.ApplyWitnessPass
import hu.bme.mit.theta.xcfa.model.*
import hu.bme.mit.theta.xcfa.passes.ChcPasses
import hu.bme.mit.theta.xcfa.passes.ProcedurePassManager
import hu.bme.mit.theta.xcfa.passes.SvLibPasses
import hu.bme.mit.theta.xcfa.passes.memory.UnsupportedPointerSplitException
import hu.bme.mit.theta.xcfa.utils.collectArithmeticTraits
import hu.bme.mit.theta.xcfa.witnesses.EntryType
import java.io.File
import java.io.FileInputStream
import java.io.FileReader
import java.util.concurrent.TimeUnit
import javax.script.ScriptEngine
import javax.script.ScriptEngineManager
import kotlin.io.path.Path
import kotlin.io.path.createTempDirectory
import kotlin.jvm.optionals.getOrNull
import org.antlr.v4.runtime.BailErrorStrategy
import org.antlr.v4.runtime.CharStreams
import org.antlr.v4.runtime.CommonTokenStream

/**
 * Builds the XCFA for the configured input.
 *
 * Failures here do not propagate: they are logged and the process exits, so a caller cannot simply
 * wrap this in a `try`. The two failure modes a caller CAN recover from are therefore handed back
 * untouched when it asks for them, and only then:
 * - [rethrowPointerSplitLimitation]: the base/offset pointer splitting of `--memory-model multi`
 *   giving up ([UnsupportedPointerSplitException]), recoverable under `--memory-model flat` (and
 *   then under `--memory-model bytes` if flat needs byte granularity).
 * - [rethrowByteGranularityLimitation]: a construct that needs byte granularity
 *   ([RequiresByteAddressedMemoryException]), recoverable under `--memory-model bytes`.
 *
 * Every other failure is reported and exits as before.
 */
fun getXcfa(
  config: XcfaConfig<*, *>,
  parseContext: ParseContext,
  logger: Logger,
  uniqueWarningLogger: Logger,
  rethrowPointerSplitLimitation: Boolean = false,
  rethrowByteGranularityLimitation: Boolean = false,
) =
  try {
    when (config.frontendConfig.inputType) {
      InputType.CHC -> {
        val chcConfig = config.frontendConfig.specConfig as CHCFrontendConfig
        parseChc(
          config.inputConfig.input!!,
          chcConfig.chcTransformation,
          parseContext,
          logger,
          uniqueWarningLogger,
        )
      }

      InputType.C -> {
        parseC(
          config.frontendConfig.specConfig as CFrontendConfig,
          config.inputConfig.input!!,
          config.inputConfig.property,
          parseContext,
          logger,
          uniqueWarningLogger,
        )
      }

      InputType.LLVM -> XcfaUtils.fromFile(config.inputConfig.input!!, ArithmeticType.efficient)

      InputType.LITMUS -> LitmusInterpreter.getXcfa(config.inputConfig.input!!)

      InputType.DSL -> {
        val kotlinEngine: ScriptEngine = ScriptEngineManager().getEngineByExtension("kts")
        kotlinEngine.eval(FileReader(config.inputConfig.input!!)) as XCFA
      }

      InputType.CFA -> {
        FileInputStream(config.inputConfig.input!!).use { inputStream ->
          try {
            return CfaDslManager.createCfa(inputStream).toXcfa()
          } catch (ex: java.lang.Exception) {
            throw java.lang.Exception("Could not parse CFA: " + ex.message, ex)
          }
        }
      }

      InputType.BTOR2 -> {
        val btor2Frontend = config.frontendConfig.specConfig as BTOR2FrontendConfig
        parseBTOR2(
          config.inputConfig.input!!,
          btor2Frontend.btor2Passes,
          parseContext,
          logger,
          uniqueWarningLogger,
        )
      }

      InputType.SVLIB -> {
        parseContext.isC = false
        parseSvLib(
          config.inputConfig.input!!,
          config.outputConfig.svLibOutputConfig,
          parseContext,
          logger,
        )
      }
    }
  } catch (e: Exception) {
    // Give the caller its chance to retry under a memory model that has no pointer splitting at
    // all, before anything is logged as a failure -- this build attempt is not the last word.
    if (rethrowPointerSplitLimitation) {
      e.pointerSplitLimitation()?.let { throw it }
    }
    if (rethrowByteGranularityLimitation) {
      e.byteGranularityLimitation()?.let { throw it }
    }
    if (config.debugConfig.stacktrace) e.printStackTrace()
    val location =
      e.stackTrace.filter { it.className.startsWith("hu.bme.mit.theta") }.first().toString()
    logger.write(Logger.Level.RESULT, "%s", "Frontend failed! ($location, $e)\n")
    exitProcess(config.debugConfig.debug, e, ExitCodes.FRONTEND_FAILED.code)
  }

/**
 * The [UnsupportedPointerSplitException] in this throwable's cause chain, or null if the failure is
 * something else entirely. The chain has to be walked because the frontend wraps failures on its
 * way out (e.g. the retry-with-bitvector-arithmetic path in [parseC]).
 */
private fun Throwable.pointerSplitLimitation(): UnsupportedPointerSplitException? {
  val seen = mutableSetOf<Throwable>()
  var current: Throwable? = this
  while (current != null && seen.add(current)) {
    if (current is UnsupportedPointerSplitException) return current
    current = current.cause
  }
  return null
}

/**
 * The [RequiresByteAddressedMemoryException] in this throwable's cause chain, or null if the
 * failure is something else. Walked for the same reason as [pointerSplitLimitation]: the frontend
 * wraps failures on their way out.
 */
private fun Throwable.byteGranularityLimitation(): RequiresByteAddressedMemoryException? {
  val seen = mutableSetOf<Throwable>()
  var current: Throwable? = this
  while (current != null && seen.add(current)) {
    if (current is RequiresByteAddressedMemoryException) return current
    current = current.cause
  }
  return null
}

private fun CFA.toXcfa(): XCFA {
  val xcfaBuilder = XcfaBuilder("chc")
  val builder = XcfaProcedureBuilder("main", ProcedurePassManager())
  this.vars.forEach(builder::addVar)

  builder.createInitLoc()
  builder.createErrorLoc()
  builder.createFinalLoc()

  val initLocation = builder.initLoc
  val errorLocation = builder.errorLoc.get()
  val finalLocation = builder.finalLoc.get()

  val locs =
    locs.associateWith {
      when {
        this.initLoc == it -> initLocation
        this.finalLoc.getOrNull() == it -> finalLocation
        this.errorLoc.getOrNull() == it -> errorLocation
        else -> XcfaLocation(it.name, metadata = EmptyMetaData).also { builder.addLoc(it) }
      }
    }
  edges.forEach {
    XcfaEdge(
        locs[it.source]!!,
        locs[it.target]!!,
        StmtLabel(stmt = it.stmt, metadata = EmptyMetaData),
        metadata = EmptyMetaData,
      )
      .apply { builder.addEdge(this) }
  }

  xcfaBuilder.addProcedure(builder)
  xcfaBuilder.addEntryPoint(builder, ArrayList())
  return xcfaBuilder.build()
}

private fun parseC(
  frontendConfig: CFrontendConfig,
  input: File,
  property: XcfaProperty,
  parseContext: ParseContext,
  logger: Logger,
  uniqueWarningLogger: Logger,
): XCFA {
  val violationWitness = property.witness?.witness?.takeIf { it.entryType == EntryType.VIOLATION }
  violationWitness?.let { ApplyWitnessPass.checkNoAvoidWaypoints(it) }
  val correctnessWitness =
    property.witness?.witness?.takeIf {
      it.entryType == EntryType.INVARIANTS && property.inputProperty != ErrorDetection.TERMINATION
    }
  var input =
    if (input.name.endsWith(".yml")) {
      try {
        val parsedYaml = Yaml.default.parseToYamlNode(input.readText())
        if (parsedYaml is YamlMap) {
          when (val files = parsedYaml.get<YamlNode>("input_files")) {
            is YamlList -> {
              val inputFile = Path(input.parent).resolve(files[0].toString()).toFile()
              logger.result("%s", "Parsing ${inputFile.name} instead of ${input.name}")
              inputFile
            }
            is YamlScalar -> {
              val inputFile = Path(input.parent).resolve(files.content).toFile()
              logger.result("%s", "Parsing ${inputFile.name} instead of ${input.name}")
              inputFile
            }
            else -> {
              logger.info("%s", "Unexpected yml content: $files")
              input
            }
          }
        } else {
          logger.info("%s", "Unexpected yml content: $parsedYaml")
          input
        }
      } catch (ex: Exception) {
        logger.info("%s", "Could not parse YAML data: ${ex.message}")
        input
      }
    } else {
      input
    }

  input =
    if (frontendConfig.useCir2c) {
      val temp = createTempDirectory()
      val copied = temp.resolve("input.${input.extension}").toFile()
      var curlyBraceCount = 0
      input.readLines().forEach { line ->
        line.forEach { c -> if (c == '{') curlyBraceCount++ else if (c == '}') curlyBraceCount-- }
        val newLine =
          if (curlyBraceCount == 0 && '{' !in line) {
            "([^(]*)\\(\\s*\\)".toRegex().replace(line) { it.groups[1]!!.value + "(void)" }
          } else {
            line
          }
        copied.appendText(newLine)
        copied.appendText(System.lineSeparator())
      }
      val transformed = temp.resolve("input-transformed.c").toFile()

      // run-cir2c.sh drives the whole Cir2C pipeline (clang -emit-cir -> preprocess ->
      // cir2c) and finds its own toolchain relative to the script, so we only pass the
      // source and the desired C output path.
      "./run-cir2c.sh ${copied.absolutePath} ${transformed.absolutePath}"
        .runCommand(frontendConfig.cir2cDir, logger)
      transformed
    } else {
      input
    }

  val xcfaFromC =
    try {
      val stream = FileInputStream(input)
      getXcfaFromC(stream, parseContext, false, property, uniqueWarningLogger, logger).first
    } catch (e: Throwable) {
      // The retry used to require `efficient`, which it never saw: FunctionVisitor resolves
      // `efficient` into integer or bitvector before the parse gets far enough to fail, so by the
      // time an exception arrives the arithmetic always reads as an explicit choice. The fallback
      // was therefore dead for exactly the programs it was written for -- one whose bit
      // manipulation the checker missed would fail with "only modelled over bitvectors" and never
      // be retried. An automatically chosen encoding may be revised; an explicitly requested one
      // may not.
      val revisable =
        parseContext.arithmetic == ArchitectureConfig.ArithmeticType.efficient ||
          (parseContext.isArithmeticAutoSelected &&
            parseContext.arithmetic != ArchitectureConfig.ArithmeticType.bitvector)
      if (revisable) {
        parseContext.arithmetic = ArchitectureConfig.ArithmeticType.bitvector
        logger.write(Logger.Level.INFO, "Retrying parsing with bitvector arithmetic...\n")
        val stream = FileInputStream(input)
        val xcfa =
          getXcfaFromC(stream, parseContext, false, property, uniqueWarningLogger, logger).first
        parseContext.addArithmeticTrait(ArithmeticTrait.BITWISE)
        xcfa
      } else {
        throw e
      }
    }
  logger.benchmark("%s", "Arithmetic: ${parseContext.arithmeticTraits}\n")
  // outside the retry above: reparsing cannot locate a waypoint that this parse did not
  violationWitness?.let { ApplyWitnessPass.checkAllWaypointsMatched(xcfaFromC, it) }
  correctnessWitness?.let { ApplyWitnessPass.checkAllInvariantsMatched(xcfaFromC, it) }
  return xcfaFromC
}

private fun parseChc(
  input: File,
  chcTransformation: ChcFrontend.ChcTransformation,
  parseContext: ParseContext,
  logger: Logger,
  uniqueWarningLogger: Logger,
): XCFA {
  var chcFrontend: ChcFrontend
  val xcfaBuilder =
    if (
      chcTransformation == ChcFrontend.ChcTransformation.PORTFOLIO
    ) { // try forward, fallback to backward
      chcFrontend = ChcFrontend(ChcFrontend.ChcTransformation.FORWARD)
      try {
        chcFrontend.buildXcfa(
          CharStreams.fromStream(FileInputStream(input)),
          ChcPasses(parseContext, uniqueWarningLogger),
        )
      } catch (e: UnsupportedOperationException) {
        logger.write(
          Logger.Level.INFO,
          "Non-linear CHC found, retrying using backward transformation...\n",
        )
        chcFrontend = ChcFrontend(ChcFrontend.ChcTransformation.BACKWARD)
        chcFrontend.buildXcfa(
          CharStreams.fromStream(FileInputStream(input)),
          ChcPasses(parseContext, uniqueWarningLogger),
        )
      }
    } else {
      chcFrontend = ChcFrontend(chcTransformation)
      chcFrontend.buildXcfa(
        CharStreams.fromStream(FileInputStream(input)),
        ChcPasses(parseContext, uniqueWarningLogger),
      )
    }
  return xcfaBuilder.build()
}

private fun parseSvLib(
  input: File,
  svLibOutputConfig: SvLibOutputConfig,
  parseContext: ParseContext,
  logger: Logger,
): XCFA {
  val frontend = SvLibFrontend()
  val xcfa =
    frontend.buildXcfa(
      FileInputStream(input),
      parseContext.metadata::create,
      logger,
      SvLibPasses(parseContext, logger),
    )
  svLibOutputConfig.generateWitness = svLibOutputConfig.generateWitness || frontend.generateWitness
  // The portfolios pick solvers and algorithm order from these, as the C frontend records them.
  xcfa.collectArithmeticTraits().forEach(parseContext::addArithmeticTrait)
  if (parseContext.arithmetic == ArchitectureConfig.ArithmeticType.efficient) {
    parseContext.arithmetic =
      if (
        ArithmeticTrait.BITWISE in parseContext.arithmeticTraits ||
          ArithmeticTrait.FLOAT in parseContext.arithmeticTraits
      )
        ArchitectureConfig.ArithmeticType.bitvector
      else ArchitectureConfig.ArithmeticType.integer
    parseContext.isArithmeticAutoSelected = true
  }
  logger.benchmark("%s", "Arithmetic: ${parseContext.arithmeticTraits}\n")
  return xcfa
}

private fun parseBTOR2(
  input: File,
  btor2Passes: Boolean,
  parseContext: ParseContext,
  logger: Logger,
  uniqueLogger: Logger,
): XCFA {
  val visitor = Btor2Visitor(logger)

  val inputBTOR2 = input.readLines().joinToString("\n")
  val cinput = CharStreams.fromString(inputBTOR2)
  val lexer = Btor2Lexer(cinput)
  val tokens = CommonTokenStream(lexer)
  val parser = Btor2Parser(tokens)
  parser.errorHandler = BailErrorStrategy()
  val context = parser.btor2()

  context.accept(visitor)

  val xcfa = Btor2XcfaBuilder().btor2xcfa(visitor.circuit, btor2Passes, parseContext, uniqueLogger)
  logger.write(Logger.Level.VERBOSE, "%s", xcfa.toDot())
  return xcfa
}

private fun String.runCommand(wd: File, logger: Logger, level: Logger.Level = Logger.Level.INFO) {
  val process =
    ProcessBuilder(*split(" ").toTypedArray()).directory(wd).redirectErrorStream(true).start()
  process.inputStream.bufferedReader().useLines { lines ->
    lines.forEach { logger.write(level, "%s%n", it) }
  }
  process.waitFor(15, TimeUnit.MINUTES)
}
