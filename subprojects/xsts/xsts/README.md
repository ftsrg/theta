## Overview

This project contains the Extended Symbolic Transition System (XSTS) formalism. The project
includes:

* Classes to represent XSTSs.
* A domain specific language (DSL) to parse XSTSs from a textual representation.
* A frontend that can parse Petri net models described in the [PNML](http://www.pnml.org/) format (
  experimental).

### Related projects

* [`xsts-analysis`](../xsts-analysis/README.md): XSTS specific analysis modules enabling the
  algorithms to operate on them.
* [`xsts-cli`](../xsts-cli/README.md): An executable tool (command line) for running analyses on
  XSTSs.

## XSTS Formalism

XSTSs consist of

* type declarations (optional)
* variables
* an initial formula describing the initial states
* a set of atomic inner transitions
* a set of atomic environmental transitions (optional)
* a set of atomic init transitions (optional)
* a property expression.

Algorithms are usually interested in proving that the property holds for every reachable state (
safety property).

### Type declarations

Custom types can be declared the following way:

`type <name> : { <literal>, . . . , <literal> }`

Example:

`type Color : { RED, GREEN, BLUE }`

### Variable declarations

The XSTS formalism contains the following built-in types:

* `integer`: Mathematical, unbounded SMT integers.
* `rational`: Mathematical SMT rationals (reals).
* `boolean`: Booleans.
* `bv[N]`: Bitvectors of `N` bits, e.g. `bv[32]`.
* `fp[E,S]`: IEEE 754 floating-point numbers with `E` exponent bits and `S` significand bits
  (counting the hidden bit), e.g. `fp[8,24]` (single) or `fp[11,53]` (double).
* `[K] -> V`: SMT arrays (associative maps) from a given key type `K` to a value type `V`.

Previously declared custom types can also be used in variable declarations.
Variables can be declared the following way:

`var <name> : <type>`

Variables can and in most cases should have initial values assigned to them, these values will be
used to construct the formula that describes the initial states of the system. Assigning initial
values is optional, but please note that for accurate model checking results all initial states
described by the formula must be valid states of the system. Initial values can be assigned during
variable declaration the following way:

`var <name> : <type> = <value> `

When using product abstraction (`PROD`), variables tagged as control variables are tracked
explicitly. A variable can be tagged as a control variable with the keyword `ctrl`:

`ctrl var <name> : <type>`

Local variables can be declared with the `local` keyword. (These variables cannot be flagged
as `ctrl`.) As these declarations are statements, they must end with semicolons.

`local var <name> : <type>`

Examples:

```
var a : integer
var b : boolean = false
var c : Color = RED
ctrl var x : integer = 0
local var y : integer = x + 2; 
```

All variable names matching the pattern `temp([0-9])+` are reserved for use by the model checker.
The type names (`bv`, `fp`, `rational`, ...), `nan`, `inf` and the names of the bitvector and
floating-point functions listed below are keywords and cannot be used as names.

### Expressions

Expressions of the XSTS can include the following:

* Identifiers (variables).
* Literals, e.g., `true`, `false` (boolean), `0`, `123` (integer). For rational, bitvector and
  floating-point literals, see
  [Rational, bitvector and floating-point numbers](#rational-bitvector-and-floating-point-numbers).
    * Array literals can be given by listing the key-value pairs and the (mandatory) default
      element, e.g., `[0 <- 182, 1 <- 41, default <- 75]`. If there are no elements, the key type
      has to be given before the default element, e.g., `[<integer>default <- 75]`.
* Comparison, e.g., `==`, `!=`, `<`, `>`, `<=`, `>=`.
* Boolean operators, e.g., `&&`, `||`, `!`, `->`.
* Arithmetic, e.g., `+`, `-`, `/`, `*`, `%`. How they behave on rationals, bitvectors and
  floating-point numbers is described in the next section.
* Array read (`a[i]`) and write (`a[i <- v]`). The syntactic sugar `array[index]:=value` is also
  available for easier array writes.

### Rational, bitvector and floating-point numbers

Besides `integer`, three numeric types are available. Pick the one that matches what the model
describes:

| Type | Values | Use it for |
|---|---|---|
| `rational` | Exact fractions of unbounded size, e.g. 1/3. | Ideal quantities where rounding should not matter (physical values, ratios, budgets). The cheapest to verify after `integer`. |
| `bv[N]` | Vectors of `N` bits, e.g. `bv[8]`, `bv[32]`. A bitvector has no sign of its own: each operation says whether it reads the bits as signed (two's complement) or unsigned. | Machine integers: wrap-around on overflow, bitwise operations, registers. |
| `fp[E,S]` | IEEE 754 floating-point numbers with `E` exponent bits and `S` significand bits, counting the hidden bit: `fp[5,11]` is half, `fp[8,24]` single (`float`), `fp[11,53]` double precision. Includes `-0.0`, the infinities and NaN. | Code or hardware that really computes in floats, when rounding, overflow or NaN can affect the property. The most expensive to verify. |

There are no implicit conversions between these types, except that integers can take part in
rational arithmetic and comparisons (`r + i`, `i <= r`). Mixing a rational with a bitvector or a
floating-point value, or two bitvectors or floats of different sizes, is a type error.

#### Literals

| Literal | Type | Examples | Meaning |
|---|---|---|---|
| Integer | `integer`; `rational` or `fp[E,S]` by context | `0`, `42` | An integer by default. Where a rational or floating-point value is expected, the same number of that type. |
| Decimal | `rational`; `fp[E,S]` by context | `1.5`, `0.1`, `2.0e-3`, `1.5E10` | An exact rational by default. Where a floating-point value is expected, the nearest value of that type (ties to even): `0.1` in `fp[8,24]` is `0.100000001490116...`. Values too large for the type become infinite, values too small become zero, as in C. |
| `nan`, `inf` | `fp[E,S]` by context | `nan`, `inf`, `-inf` | Not-a-number and positive infinity. Only allowed where the floating-point type is known from the context. Negative zero is written `-0.0`. |
| Bitvector | `bv[N]` | `8'b00001111`, `8'd15`, `8'd-1`, `16'xBEEF` | The size `N`, then `b` (binary), `d` (decimal) or `x` (hexadecimal) and the digits, without spaces. The value must fit in `N` bits; negative decimals are stored in two's complement (`8'd-1` equals `8'd255`). |

The *context* of a literal is the variable it is assigned to or initializes (`x := 0.1`,
`var x : fp[8,24] = 0.1`), the other operand of its operator (`x + 0.1`, `x == nan`,
`if c then x else 0.1`), the other parameters of a function (`fpmax(x, 0.0)`), or the element type
of an array (`a[0] := 0.1`). A literal whose type cannot be inferred this way gets its default
type.

#### Operators

| Operator | `rational` | `bv[N]` | `fp[E,S]` |
|---|---|---|---|
| `+`, `-`, `*` | Exact | Modulo 2<sup>N</sup> (wrap-around) | Rounded to nearest, ties to even |
| `/` | Exact | Not allowed: use `bvudiv` or `bvsdiv` | Rounded to nearest, ties to even |
| `%`, `rem` | Not allowed | Not allowed: use `bvsmod`, `bvurem` or `bvsrem` | Not allowed: use `fprem` |
| Unary `-`, `+` | Negation | Two's complement negation | Flips the sign, exactly (`-0.0` is the negation of `0.0`) |
| `==`, `!=` | Exact equality | Bitwise equality | IEEE equality: `nan` is unequal to everything, itself included, and `-0.0 == 0.0` |
| `<`, `<=`, `>`, `>=` | Exact ordering | Not allowed: use the signed or unsigned comparisons below | IEEE ordering: false if either side is `nan` |
| `if c then a else b` | Yes | Yes | Yes |

#### Bitvector functions

The operands must have the same size, except where noted. The names follow SMT-LIB.

| Function | Result | Meaning |
|---|---|---|
| `bvand(a, b)`, `bvor(a, b)`, `bvxor(a, b)`, `bvnot(a)` | `bv[N]` | Bitwise and, or, exclusive or, complement |
| `bvshl(a, n)` | `bv[N]` | Shift left by `n` bits, filling with zeros |
| `bvlshr(a, n)`, `bvashr(a, n)` | `bv[N]` | Shift right by `n` bits: logical (filling with zeros) or arithmetic (filling with the sign bit) |
| `bvrol(a, n)`, `bvror(a, n)` | `bv[N]` | Rotate left or right by `n` bits |
| `bvudiv(a, b)`, `bvsdiv(a, b)` | `bv[N]` | Unsigned or signed division, rounding toward zero |
| `bvurem(a, b)`, `bvsrem(a, b)` | `bv[N]` | Unsigned or signed remainder; the signed one takes the sign of `a`, like `%` in C |
| `bvsmod(a, b)` | `bv[N]` | Signed modulo; takes the sign of `b` |
| `bvult`, `bvule`, `bvugt`, `bvuge` `(a, b)` | `boolean` | Unsigned `<`, `<=`, `>`, `>=` |
| `bvslt`, `bvsle`, `bvsgt`, `bvsge` `(a, b)` | `boolean` | Signed (two's complement) `<`, `<=`, `>`, `>=` |
| `bvconcat(a, b)` | `bv[N+M]` | The bits of `a` followed by the bits of `b`; the sizes may differ |
| `bvextract(a, from, until)` | `bv[until-from]` | Bits `from` to `until - 1`, where bit 0 is the least significant; `from` and `until` are integer literals |
| `bvzext(a, bv[M])`, `bvsext(a, bv[M])` | `bv[M]` | Widen to `M` bits, filling with zeros or with the sign bit |

#### Floating-point functions

Functions that round take an optional rounding mode in brackets after their name, e.g.
`fpadd[RTZ](x, y)`: `RNE` to nearest, ties to even (the default, also used by `+`, `-`, `*` and
`/`), `RNA` to nearest, ties away from zero, `RTP` toward +∞, `RTN` toward −∞, and `RTZ` toward
zero. The operands must have the same type, except for `fptofp`.

| Function | Result | Rounds | Meaning |
|---|---|---|---|
| `fpadd(a, b)`, `fpsub(a, b)`, `fpmul(a, b)`, `fpdiv(a, b)` | `fp[E,S]` | Yes | `+`, `-`, `*`, `/` with a chosen rounding mode |
| `fpsqrt(a)` | `fp[E,S]` | Yes | Square root (`nan` for a negative `a`) |
| `fproundtoint(a)` | `fp[E,S]` | Yes | Rounds to an integral value, kept as a float (`2.5` becomes `2.0` with `RNE`) |
| `fptofp(a, fp[E2,S2])` | `fp[E2,S2]` | Yes | Converts to another floating-point type, e.g. from single to double precision |
| `fprem(a, b)` | `fp[E,S]` | No | IEEE remainder `a - b * n`, where `n` is `a / b` rounded to the nearest integer (unlike `fmod` in C) |
| `fpabs(a)` | `fp[E,S]` | No | Absolute value |
| `fpmin(a, b)`, `fpmax(a, b)` | `fp[E,S]` | No | Minimum or maximum; if one operand is `nan`, the result is the other one |
| `fpisnan(a)` | `boolean` | No | Whether `a` is `nan`. Use this instead of `a == nan`, which is always false |

#### Example

```
var level   : rational  = 50.0           // exact
var x       : fp[8,24]  = 0.1            // the float nearest to 0.1
var total   : fp[11,53] = 0.0
var counter : bv[8]     = 8'd250

trans {
    assume counter != 8'd0;
    level := level + 5 / 2;              // exactly 2.5 more in each step
    x := x + 0.1;                        // rounded float addition
    total := fpadd[RTZ](total, fptofp(fpabs(x), fp[11,53]));
    counter := counter + 8'd3;           // 250, 253, then wraps around to 0 and stops
}

init {}

env {}

prop {
    // 250 and 253 are -6 and -3 as signed 8-bit numbers
    level >= 0 && !fpisnan(x) && bvsle(counter, 8'd0)
}
```

### Transitions

The behaviour of XSTSs can be described using transitions. A transition is an atomic sequence of
statements. Statements can be:

* atomic statements (atomic statements always end with semicolons):
    * assignments of the form `<varname> := <expr>`, where `<varname>` is the name of a variable
      and `<expr>` is an expression of the same type
    * assumptions of the form `assume <expr>`, where `<expr>` is a boolean expression
    * havocs of the form `havoc <varname>`
    * local variable declarations
* composite statements:
    * nondeterministic choices of the form `choice { <statement> } or { <statement> }`, with 1 or
      more branches
    * sequences of the form `<statement> <statement> <statement>`
    * blocks
    * if statements with an optional else branch `if (<expr>) <statement> else <statement>`
    * loops of the form `for <varname> from <intexpr> to <intexpr> do <statement>`,
      where `<intexpr>` has to be evaluable before the start of the loop and `<statement>` must not
      affect the value of `<intexpr>` (experimental, can only be used with `--optimizestmts ON`, the
      upper bound is not included in the range, the loop variable only exists in the loop body)

Only those branches of a choice statement are considered for execution, of which all contained
assumptions evaluate to true.

Example:

```
x := 1;
choice {
    assume y<2;
    x := x+y;
} or {
    local var z: integer = x + 4;
    z := 2;
    choice {
        assume true;
    } or {
        havoc y;
    }
    for i from 1 to z do {
      z := i+1;
    }
    x := x-1;
}
y := y * 2;
```

An XSTS contains 3 sets of transitions, each having different semantics. During the operation of the
system the transitions to be executed are selected from the sets of inner and environmental
transitions in an alternating manner. Transitions from the set of inner transitions are only
selected for execution once, at the beginning.
This means that the transitions of the system will fire in the following order:

```
<init>
<env>
<inner>
<env>
<inner>
<env>
...
```

Where `<init>`, `<env>` and `<inner>` refer to transitions selected from the corresponding sets.

#### Inner transitions

Inner transitions describe the behaviour of the system. The set of inner transitions can be declared
the following way:

```
trans {
    <statement>
    ... 
    <statement>
} or {
    <statement>
    ...
    <statement>
}
```

Each branch is interpreted as a separate transition.

#### Environmental transitions

Environmental transitions are used to describe the environment's effect on the system, for example
incoming and outgoing events.

```
env {
    <statement>
    ... 
    <statement>
} or {
    <statement>
    ...
    <statement>
}
```

If you do not wish to use environmental transitions in your system, then leave the brackets
empty: `env {}` This will result in a skip statement, which does nothing.

#### Init transitions

Init transitions are used to express more complex initialization steps that cannot be expressed
using the initial values assigned in variable declarations. Please note that init transitions alone
are not sufficient to express the initial states of a system, the initial values of the variable
declarations alone have to describe a valid state of the system.

```
init {
    <statement>
    ... 
    <statement>
} or {
    <statement>
    ...
    <statement>
}
```

If you do not wish to use environmental transitions in your system, then leave the brackets
empty: `init {}` This will result in a skip statement, which does nothing.

### Property expression

The invariant that holds in every state of a correct model can be described the following way,
where `<expr>` is a boolean expression:

```
prop {
    <expr>
}
```

If a state in which this expression does not hold is reachable from any of the initial states, then
the model is unsafe.

### Textual Representation (DSL)

An example XSTS realizing a counter:

```
var x: integer = 0

trans {
    assume x<5;
    x:=x+1;
} or {
    x:=x;
}

init {}

env {}
```

An example property stating that the value of x will always be greater than or equal to 0:

```
prop {
    x>=0
}
```

A different example:

```
type Main_region : { __Inactive__, Normal, Error}
var signal_alert_Out : boolean = false
var signal_step_In : boolean = false
var main_region : Main_region = __Inactive__


trans {
    assume (main_region == Normal && signal_step_In == true);
    main_region := Error;
    signal_alert_Out := true;
} or {
    assume (main_region == Error && signal_step_In == true);
    main_region := Normal;
} or {
    assume (!(main_region == __Inactive__) && !((main_region == Normal && signal_step_In == true) || (main_region == Error && signal_step_In == true)));
}


init {
    main_region := Normal;
}

env {
    choice {
    	signal_step_In := true;
    } or {
    	signal_step_In := false;
    }
    signal_alert_Out := false;
}
```

This is equivalent to the following state machine:

![State machine](state_machine.png)

Note how incoming and outgoing events are described as boolean variables and handled in
environmental transitions.

### PNML frontend (experimental)

The PNML frontend can parse Petri net models described in the [PNML](http://www.pnml.org/) format
and automatically transform them to equivalent XSTS models. Currently standard, discrete Petri nets
are supported with weighted arcs. For examples, see
the [test models](../xsts-analysis/src/test/resources/model/pnml).
## Further reading

The full publication list is at [theta.mit.bme.hu/publications](https://theta.mit.bme.hu/publications/).

* [Formal verification of engineering models via extended symbolic transition systems](https://theta.mit.bme.hu/publications/mondokmBsc2020.pdf) (BSc, 2020) — introduces XSTS and its integration into the Gamma framework.
* [Efficient formal verification of component-based engineering models](https://theta.mit.bme.hu/publications/mondokmMsc2022.pdf) (MSc, 2022) — the extensions that made an industrial SysML case study verifiable.
* [Exploiting Hierarchy in the Abstraction-Based Verification of Statecharts Using SMT Solvers](https://doi.org/10.4204/EPTCS.245.3) (FESCA 2017) — an encoding of hierarchical statecharts with variables, enabling SMT-based exploration and bounded model checking.
* [Hierarchical Abstraction for the Verification of State-based Systems](https://theta.mit.bme.hu/publications/czipobBsc2016.pdf) (BSc, 2016) — CEGAR that takes statechart hierarchy into account during refinement.
