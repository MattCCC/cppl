# CPPL Kernel Reference

**The core calculus the trusted proof kernel checks, as implemented**

Formal core: `cppl-core-0.19.0` — Kernel: `cppl-kernel-0.19.0`
(`kernel/include/cppl/kernel/version.hpp`)

**Status:** Active kernel reference. The kernel implementation, formal model
and this document remain open to changes. Semantic changes retain the
versioning and review requirements in section 18.

This document states exactly the calculus the kernel in `kernel/` decides: its
types, terms, propositions and evidence, the typing and well-formedness
judgments, substitution, normalization, the nineteen rules, the translation of
arithmetic facts into integer constraints, certificate checking, and the limits
under which all of it fails closed. It then describes how the kernel is tested
and how the calculus is to be mechanized.

It is the reference for one version of the core. `FOUNDATIONS.md` is
authoritative for the mathematical interpretation of the proof concepts and
`TRUST.md` for what must be trusted; `SPEC.md` decides what the source language
means. What this document adds is precision about the fragment the kernel
implements. The kernel MUST implement exactly the rules stated here for the
version named above. A difference between the two is a defect that is resolved
before either is believed, and neither is changed to agree with the other
without the review a kernel change requires (`AGENTS.md` 7, 37,
`.agents/skills/cppl-kernel-change`). A change to anything this document states
changes the formal core and raises its version.

The names used below are the kernel's own C++ names where that helps an auditor
find the code; the notation is otherwise the metasyntax of `FOUNDATIONS.md` 4.

---

## Contents

1. The boundary
2. Types
3. Integer types
4. Terms and primitives
5. Typing
6. Definitions and contexts
7. Propositions and well-formedness
8. Substitution and shifting
9. Normalization
10. Evidence and the checking judgment
11. The rules
12. Linear arithmetic
13. Certificate checking
14. Limits and resource failure
15. What the kernel does not contain
16. Testing
17. Mechanization plan
18. Changing the core

---

## 1. The boundary

The kernel has one entry point that can establish a proposition:

```cpp
std::expected<Acceptance, Rejection>
check(const Context&, const Proposition&, const ProofTerm&, const CoreLimits&);
```

`Acceptance` can be constructed only by `check` (it is the one friend of its
private constructor), and it carries the proposition that was checked. The
kernel links nothing but the C++ standard library; the architecture tests
refuse a dependency on the frontend, the Clang bridge, VIR, solvers, diagnostics
rendering or editor tooling (`kernel/CMakeLists.txt`,
`tests/architecture/dependency_boundaries.sh`, `TRUST.md` 5.4).

Above the kernel, an obligation becomes `PROVEN` only through
`obligations::Verdict::proven`, which compares the proposition the acceptance
carries with the obligation's goal closed over exactly the trusted premises the
verdict will name:

```text
acceptance.proposition() == relative_to(premises, goal)
relative_to([Q1, ..., Qn], G) = Q1 -> ... -> Qn -> G
```

Anything else is `UNRESOLVED` (`compiler/obligations/src/status.cpp`). A trusted
law therefore reaches the kernel only as the premise of an implication the
kernel checks; the kernel itself has no axiom, no assumption environment and no
way to admit a proposition without evidence (`TRUST.md` TCB-CORE-010,
TCB-CORE-012).

Every producer of evidence — automation, the refutation search, elaborated
written proofs, AI — is outside the kernel and untrusted (`TRUST.md` 6).

---

## 2. Types

```text
T ::= int(w, s)            machine integer: w in 1..64, s in {signed, unsigned}
    | int(0, signed)       the mathematical integers `@Z` (`kMathInteger`)
    | value(id, [T1..Tn])  abstract nominal value with n total observations
    | indexed(T, k)        homogeneous finite domain of k >= 1 components of type T
    | float(F)             IEEE 754 binary floating point: F in {binary32, binary64}
```

`int(1, unsigned)` is the Boolean type `u1` (`kBoolean`): comparisons,
representability tests and negation yield it, and a proposition about a
condition is an equality at it (section 7).

`int(0, signed)` is `@Z` (`SPEC.md` 19.1, `FOUNDATIONS.md` 39), written `z`; the
machine integer types are the others (`is_machine`). `@N` is not a type of the
core: the elaborator states a value of `@N` as one of `@Z` together with its
nonnegativity, as a premise where it is assumed and an obligation where it is
produced (`SPEC.md` 19.1). `int(0, unsigned)` is no type.

`float(F)` (RFC 0030, `SPEC.md` 30) has the values of the IEEE 754 binary
format `F` (section 3). It is not an integer type: no integer primitive, fold,
rule or arithmetic translation applies to it, and nothing converts between a
float and an integer but `fof_int` and `ftrunc` (section 4).

A `value` type is identified by its identity string and its signature together;
two types are one type exactly when they are structurally equal. An `indexed`
type's extent is part of its identity, so `indexed(T, 4)` and `indexed(T, 8)`
are different types. A symbolic C++ extent is not a type: it is carried by the
bounds obligation of the access that needs it (`FOUNDATIONS.md` 45).

A type is **supported** (`is_supported`) when:

- every integer type is a machine integer type, width in 1..64, or
  `int(0, signed)`;
- every `value` identity is non-empty and at most 4096 bytes, with at most 256
  observations;
- every `indexed` type has exactly one element type and an extent of at least 1;
- every `float` type has the format binary32 or binary64;
- the type has at most 4096 nodes and nests at most 64 deep.

An unsupported type is malformed, and a proposition or term mentioning one is
rejected, never approximated.

Types are ordered and printed by `describe(Type)`. The printed form of a `value`
type prefixes its identity with the identity's length, `@Z` prints as `z`,
which no machine type does, and a float type prints as `float(binary32)` or
`float(binary64)`, which no other type does, so the printed forms of distinct
types are distinct;
the term order of section 9 relies on that.

---

## 3. Integer types

For a machine integer type `T = int(w, s)`, `w` in 1..64:

```text
min(T) = -2^(w-1)       max(T) = 2^(w-1) - 1       if s = signed
min(T) = 0              max(T) = 2^w - 1           if s = unsigned
range(T) = { v in Z | min(T) <= v <= max(T) }
wrap(T, v) = the unique u in range(T) with u = v (mod 2^w)
```

For `@Z = int(0, signed)` there is no least or greatest value:

```text
range(@Z) = Z
wrap(@Z, v) = v
```

Values are held as 128-bit integers (`Wide`), which hold every value, product
and certificate combination the kernel forms for widths up to 64. Every
operation on them that could leave 128 bits is overflow-checked, and an
overflow rejects rather than wraps (`TRUST.md` TCB-CORE-009).

A value of `@Z` the kernel holds has magnitude at most `2^127 - 1`
(`kUnboundedMagnitude`), so that its negation is always held too. That bound
limits what evidence can state, never what a value of `@Z` is: a literal beyond
it is malformed (section 5), and a sum, product or coefficient that would leave
it rejects the evidence (section 14). No rule ever reduces a value of `@Z`.

The core never exchanges a machine integer for a mathematical one
(`FOUNDATIONS.md` 2.3): `@Z` and every machine type are distinct types, a
machine value reaches `@Z` only through an explicit `convert`, which is exact
there, and a value of `@Z` reaches a machine type only through a `convert`,
which wraps (section 4).

**Floating-point values** (RFC 0030). The values of `float(F)` are those
`formal/rocq/FloatOps.v` defines at the format: `+0` and `-0`, `+inf` and
`-inf`, one NaN, and the nonzero finite values the format represents. A
finite value is an integer multiple of the least subnormal, `2^emin`:

| format | precision `P` | `emin` | largest finite value |
| --- | --- | --- | --- |
| binary32 | 24 | -149 | `(2^24 - 1)·2^104` |
| binary64 | 53 | -1074 | `(2^53 - 1)·2^971` |

An operation's exact result is rounded once, to nearest with ties to even, and
a result at or beyond the overflow threshold rounds to an infinity of its sign
(IEEE 754-2019 4.3.1, 7.4). An exact zero result has the sign IEEE 754 gives
it. There is no other rounding mode, no NaN payload, no signaling NaN, no
exception flag and no floating-point environment: a float is a value, and the
environment a program runs in is a target assumption reported beside a claim
(`SPEC.md` FLOAT-004), never a fact of the core.

---

## 4. Terms and primitives

```text
t ::= #i                     variable (de Bruijn index; #0 is the innermost binder)
    | lit(T, v)              literal; T an integer type
    | d(t1, ..., tn)         application of an admitted definition d
    | prim(op, T, t1..tn)    primitive operation op stated at integer type T
    | proj(D, i, t)          the i-th observation of t, a value of type D = value(...)
    | elem(D, t, u)          indexed or keyed observation of t at u
    | flit(F, b)             float literal: F a format, b its IEEE 754 encoding
    | fprim(op, T, t1..tn)   float primitive operation op, annotated with T
```

A primitive denotes exactly one total operation on values of `T`. It is not a
C++ operator: lowering a C++ operator onto primitives, together with the side
conditions C++ requires for defined behavior, is the elaborator's
responsibility (`SPEC.md` 29, RFC 0019). For `a`, `b` the values of the
operands:

| `op`             | arity | operand types | result | value                                                  |
| ---------------- | ----- | ------------- | ------ | ------------------------------------------------------ |
| `add_wrap`       | 2     | `T, T`        | `T`    | `wrap(T, a + b)`                                       |
| `sub_wrap`       | 2     | `T, T`        | `T`    | `wrap(T, a - b)`                                       |
| `mul_wrap`       | 2     | `T, T`        | `T`    | `wrap(T, a * b)`                                       |
| `eq` `ne`        | 2     | `T, T`        | `u1`   | `a = b`, `a != b`                                      |
| `lt` `le` `gt` `ge` | 2  | `T, T`        | `u1`   | the order of the values in `range(T)`                  |
| `not`            | 1     | `u1` (T = u1) | `u1`   | `1 - a`                                                |
| `select`         | 3     | `u1, T, T`    | `T`    | the second operand if the first is 1, else the third   |
| `add_fits`       | 2     | `T, T`        | `u1`   | 1 iff `a + b` (unbounded) is in `range(T)`             |
| `sub_fits`       | 2     | `T, T`        | `u1`   | 1 iff `a - b` (unbounded) is in `range(T)`             |
| `mul_fits`       | 2     | `T, T`        | `u1`   | 1 iff `a * b` (unbounded) is in `range(T)`             |
| `quot`           | 2     | `T, T`        | `T`    | 0 if `b = 0`, else `wrap(T, trunc(a / b))`             |
| `rem`            | 2     | `T, T`        | `T`    | `a` if `b = 0`, else `a - trunc(a / b) * b`            |
| `convert`        | 1     | any integer   | `T`    | `wrap(T, a)`                                           |

The table is the same at `@Z`, where `wrap` is the identity: `add_wrap`,
`sub_wrap` and `mul_wrap` are exact, the order is the order of the integers,
`quot` is the truncated quotient (by `-1`, the exact negation), `convert` into
`@Z` is exact from every integer type and `convert` from `@Z` into a machine
type wraps. The representability tests are not primitives of `@Z` (section 5):
every exact result is in `range(@Z)`, so they would state nothing there.

`trunc` rounds toward zero. `quot` and `rem` are made total: the cases C++
leaves undefined (a zero divisor, the least signed value over `-1`) are the
lowering's obligations, never these definitions (`SPEC.md` ARITH-007,
DEFINEDBEHAVIOR-002, DEFINEDBEHAVIOR-003). `convert` is C++'s conversion to an
unsigned type exactly, and C++20's to a signed one; the lowering owes
representability wherever a signed target may not hold the value (ARITH-008),
and never states a conversion to `bool` with it.

`proj` and `elem` are uninterpreted observations: they have no reduction rule,
and the kernel admits neither injectivity nor extensionality for them (`TRUST.md`
TCB-CORE-016). Forming `elem(D, t, u)` proves nothing about `u`; in particular it
does not prove `u < k`, which the C++ subscript owes separately (`SPEC.md`
STORAGE-005).

**Float literals** (`FloatLiteral`, RFC 0030). `flit(F, b)` carries a format
and one unsigned integer `b`, held in a `std::uint64_t`: the IEEE 754
interchange encoding of its value (IEEE 754-2019 3.4), the bit pattern a C++
`float` or `double` holding the value has. For binary32 the high 32 bits are
zero. With `hp = 2^(P-1)` (2^23, 2^52), `top` the all-ones biased exponent
(255, 2047) and `span = (top + 1)·hp` the weight of the sign bit (2^31, 2^63),
`b = s·span + E·hp + T` with `0 <= T < hp` and `0 <= E <= top`, and `b`
denotes:

| `E` | `T` | value |
| --- | --- | --- |
| `top` | `0` | `+inf` or `-inf`, by `s` |
| `top` | not `0` | NaN |
| `0` | `0` | `+0` or `-0`, by `s` |
| `0` | not `0` | `±T·2^emin`, a subnormal |
| `1` to `top - 1` | any | `±(hp + T)·2^(E - 1 + emin)`, a normal value |

`b` is **canonical** when `b < 2·span` and, if it denotes NaN, `b` is
`top·hp + hp/2`: `0x7FC00000` for binary32 and `0x7FF8000000000000` for
binary64. A non-canonical literal is malformed. Two canonical literals of one
format denote the same value exactly when their encodings are equal
(`decode_inj` in `formal/rocq/FloatEncode.v`).

**Float primitives** (`FloatPrim`, `FloatOp`, RFC 0030). The annotation `T` is
the operands' type `float(F)` for the arithmetic, the comparisons and the
classification, and the target for a conversion. For `x`, `y` the values of the
operands, each operation is `FloatOps.v`'s:

| `op`                         | arity | operand types  | result | value                                   |
| ---------------------------- | ----- | -------------- | ------ | --------------------------------------- |
| `fadd` `fsub` `fmul` `fdiv`  | 2     | `T, T`         | `T`    | `x + y`, `x - y`, `x * y`, `x / y`, rounded |
| `fneg`                       | 1     | `T`            | `T`    | `x` with its sign flipped; NaN for NaN  |
| `feq` `flt` `fle`            | 2     | `T, T`         | `u1`   | IEEE 754 equality and order; 0 if either is NaN |
| `funord`                     | 2     | `T, T`         | `u1`   | 1 iff either is NaN                     |
| `is_nan` `is_inf` `is_finite`| 1     | `T`            | `u1`   | the class of `x`; a zero is finite      |
| `signbit`                    | 1     | `T`            | `u1`   | the sign of `x`; 0 for NaN              |
| `fof_int`                    | 1     | any integer    | `T`    | the integer, rounded                    |
| `ftrunc`                     | 1     | any float      | `T`    | `wrap(T, trunc(x))`; 0 for a non-finite `x` |
| `fconvert`                   | 1     | any float      | `T`    | `x` rounded to `T`'s format             |

`FloatOp` lists them in this order: `FAdd`, `FSub`, `FMul`, `FDiv`, `FNeg`,
`FEq`, `FLt`, `FLe`, `FUnord`, `IsNan`, `IsInf`, `IsFinite`, `Signbit`,
`FOfInt`, `FTrunc`, `FConvert`. In `feq`, `+0` and `-0` are equal and NaN is
equal to nothing. `fadd` of two zeros is `-0` exactly when both are `-0`; an
infinity plus the opposite infinity, zero times infinity, zero over zero and
infinity over infinity are NaN, and a nonzero finite value over a zero is an
infinity. Like `quot`, the float primitives are total: NaN and infinity are
values of the type, and the operations C++ leaves undefined, or an `ftrunc` out
of the target's range, are the lowering's obligations (`SPEC.md` FLOAT-003),
never these definitions.

The term formers and proof formers are fixed by `static_assert`s on the variant
sizes (`term.hpp`, `proof.hpp`), so a new alternative fails to compile until
every site that decides what it means has been reviewed.

---

## 5. Typing

`Γ` lists the types of the enclosing binders outermost first; `#i` denotes
`Γ[|Γ| - 1 - i]`. `Σ` is the context of admitted definitions (section 6). The
judgment `Σ; Γ ⊢ t : T` (`type_of`) is:

```text
i < |Γ|    T = Γ[|Γ|-1-i] supported
---------------------------------------- var
Σ; Γ ⊢ #i : T

T supported    v in range(T)    |v| <= 2^127 - 1 if T = @Z
---------------------------------------- lit
Σ; Γ ⊢ lit(T, v) : T

d = (T1..Tn) -> R in Σ    Σ; Γ ⊢ ti : Ti  (each i)
---------------------------------------- call
Σ; Γ ⊢ d(t1..tn) : R

D = value(id, [U0..Um-1]) supported    i < m    Σ; Γ ⊢ t : D
---------------------------------------- proj
Σ; Γ ⊢ proj(D, i, t) : Ui

D = indexed(U, k) supported    Σ; Γ ⊢ t : D    Σ; Γ ⊢ u : int(w, s)
---------------------------------------- elem
Σ; Γ ⊢ elem(D, t, u) : U

D = value("cppl:math:lookup", [K,U]) supported    Σ; Γ ⊢ t : D    Σ; Γ ⊢ u : K
---------------------------------------- elem (keyed)
Σ; Γ ⊢ elem(D, t, u) : U

F a format    b canonical for F
---------------------------------------- flit
Σ; Γ ⊢ flit(F, b) : float(F)
```

and for `prim(op, T, ...)` with `T` a supported integer type and exactly
`arity(op)` operands, each operand typed as the table of section 4 requires
(the first operand of `select` at `u1`, the operand of `convert` at any integer
type, every other operand at `T`, `T = u1` for `not`, and `T` a machine type
for `add_fits`, `sub_fits` and `mul_fits`); the result type is `u1` for the
comparisons and representability tests and `T` otherwise. An index of any
integer type, `@Z` included, types an `elem`.

For `fprim(op, T, ...)` with exactly `arity(op)` operands: the arithmetic,
`fneg`, the comparisons and the classification take `T = float(F)` and every
operand at `T`; `fof_int` takes `T = float(F)` and an operand of any integer
type, `@Z` included; `fconvert` takes `T = float(F)` and an operand of any
float type; `ftrunc` takes `T` a machine integer type and an operand of any
float type. The result type is `u1` for the comparisons and the classification
and `T` otherwise. Typing descends at most `max_term_depth` levels.

Typing is decided by structure alone; no rule converts between types, and two
types are compared by structural equality.

---

## 6. Definitions and contexts

A definition `d` is `(id, name, [T1..Tn], R, body)`: a total first-order
function whose body is a term over its parameters, parameter 0 being the
outermost binder. `name` is diagnostic text; identity is `id`.

`Context::define` admits a definition only when its `id` is new, every
parameter type and `R` are supported, and `Σ; [T1..Tn] ⊢ body : R` holds **in
the context as it stands before the definition is added**. A definition can
therefore call only definitions admitted before it: the call graph is acyclic by
construction, which is why unfolding terminates. A recursive or looping C++ function
is never admitted as a definition (`STATUS.md`, Termination status).

### Derived definitions

The separate `cppl_kernel_derived` library implements RFC 0040. It produces
ordinary inputs to this calculus. Neither derived operation can issue an
`Acceptance`. The kernel replays the resulting evidence using its ordinary rules.

For `define_recursive`, let Γ be the unchanged parameters and R the result.
The base checks at R under Γ and the step at R under Γ, @Z, R in the
original context. The last two binders denote the predecessor and the
previous result. A recursive reference can only use that result. Given
a natural rank n, the operation admits the step and the following rows
in order through n.

```text
row(0)(x)   = base(x)
row(k+1)(x) = step(x, k, row(k)(x))
```

Each edge to another row decreases the rank by one. The step and base
can call only earlier definitions outside this expansion. Even at rank
zero both equations must type check. At most 32 parameters and ranks
0 through 128 are supported. The step uses the supplied starting ID,
followed by consecutive row IDs. Exhaustion of the uint32 ID space,
any collision or any refused admission leaves the original context and
revision intact. A successful expansion commits once. Ordinary
normalization budgets still apply, including on nested applications.
Before allocating rows, the builder budgets 2^20 units for the copied
context, both equations and all generated signatures and bodies. Nodes
and bytes of names each cost one unit. New equation terms have maximum
depth 256.

For `apply_family`, let P be a membership proposition under at most
32 indices and one carrier binder (DEP-001, DEP-007). The checker
validates the universal closure A of P by checking the identity A → A.
This establishes no instance of P. Each actual index must have the
declared type in the caller's context, including unused indices. Remove
binders outermost first with section 8 substitution at the number of
remaining binders. The result is a carrier and its predicate under
one binder. `expand_membership` also checks and substitutes the value.
Both operations take the enclosing types in outermost-first order.

When the compiler is still constructing the enclosing binders,
`lowering::open_membership` checks closed arguments immediately. For
open arguments the enclosing kernel check must see an occurrence at
the declared type. If the predicate drops the argument or uses it
only in positions such as the source of a conversion, the builder
conjoins a typed reflexive equality on that argument. This keeps the
type check inside the member's scope. Index domains stay separate so
they can be required even for an empty collection.

The input trees have maximum depth 256. The predicate size times the
sum of actual sizes may not exceed 2^20. Sizes include embedded type
nodes and nominal name bytes. An additional budget of 2^23 units per
expansion accounts for closure, intermediate substitutions and retained
type checks. The bounds are conservative. A missing component, index
overflow or failed formation check refuses expansion.

---

## 7. Propositions and well-formedness

```text
P, Q ::= Eq(T, t, u)       propositional equality at T
       | Forall(T, P)      universal quantification; P under one more binder
       | P -> Q            implication; binds no term variable
       | P && Q            conjunction
       | P || Q            disjunction
       | False             falsity
       | Exists(T, P)      existential quantification; P under one more binder
```

`Σ; Γ ⊢ P prop` (`validate_proposition`) holds when every `Forall` and `Exists`
binder is a supported type and, for every `Eq(T, t, u)` in `P`, `Σ; Γ' ⊢ t : T`
and `Σ; Γ' ⊢ u : T` under the binders `Γ'` enclosing it; it descends at most
`max_term_depth` levels. `False` states nothing about any term. `Exists` binds
its variable exactly as `Forall` does (RFC 0023).

A Boolean condition `c` (a term of type `u1`) becomes a proposition by
`pred(c, positive)`, which strips `not` (flipping `positive` each time) and then:

```text
pred(eq(T, a, b), true)   = Eq(T, a, b)
pred(ne(T, a, b), false)  = Eq(T, a, b)
pred(eq(T, a, b), false)  = pred(ne(T, a, b), true) = Eq(u1, eq(T, a, b), 0)
pred(c, positive)         = Eq(u1, c, positive ? 1 : 0)   otherwise
```

Each is equivalent, in the machine semantics, to `c` evaluating to `positive`.

`Eq(float(F), a, b)` is identity of values: `+0` and `-0` are different values,
and NaN is the value NaN. It is a congruence for every primitive, since each is
a function of values, and it is not C++'s `==`: the lowering states a C++
comparison of floats only by `feq`, `flt` and `fle` as an equality at `u1`
(RFC 0030), never by `Eq` at a float type.

---

## 8. Substitution and shifting

Terms use de Bruijn indices, so substitution is defined without names and
cannot capture (`TRUST.md` TCB-CORE-005).

`shift(t, n, c)` raises every variable at or above the cutoff `c` by `n`; it is
the restatement of `t` under `n` more binders inserted at depth `c`. On a
proposition it passes under a `Forall` or an `Exists` with `c + 1`, and leaves
`False` alone.

`t[a]_k` (`instantiate(t, a, k)`) replaces the binder `k` levels out with `a`
and closes the gap it leaves:

```text
#i[a]_k = shift(a, k, 0)    if i = k
        = #(i - 1)          if i > k
        = #i                if i < k
```

and structurally elsewhere, passing under a `Forall` or an `Exists` with
`k + 1`. The argument
is stated outside the binder it replaces, so it is shifted by the binders it
descends through: a variable it mentions keeps denoting what it denoted. `P[a]`
abbreviates `P[a]_0`.

Inside a definition body, unfolding (`substitute`) replaces parameter `#i` by
the `(n - 1 - i)`-th argument; a body has no binders of its own, so no shifting
is needed, and a variable that is not a parameter is rejected.

Every rule that closes a goal rests on these operations: reflexivity on
normalization, universal elimination, equality elimination, conditional
elimination, induction and existential introduction on substitution, hypothesis
use and existential elimination on shifting.

---

## 9. Normalization

Definitional equality is decided by normalization: two terms are definitionally
equal exactly when their normal forms `nf(t)` are the same term (`TRUST.md`
TCB-CORE-004). Normalization is deterministic and every rewrite it performs is
an identity of the machine semantics of section 4.

```text
nf(#i)               = #i
nf(lit(T, v))        = lit(T, v)
nf(d(t1..tn))        = nf(body_d with its parameters replaced by nf(t1)..nf(tn))
nf(proj(D, i, t))    = proj(D, i, nf(t))
nf(elem(D, t, u))    = elem(D, nf(t), nf(u))
nf(prim(op, T, ts))  = norm_op(T, nf(ts))
nf(flit(F, b))       = flit(F, b)
nf(fprim(op, T, ts)) = fnorm(op, T, nf(ts))
```

Free variables, observations and anything the rules below do not fold are
opaque. `norm_op` is:

- **Ring operations** (`add_wrap`, `sub_wrap`, `mul_wrap`). The operands are
  read as a polynomial over the ring of integers modulo `2^w`: a literal of
  `T` is a constant, a ring operation of `T` combines its operands' polynomials,
  and any other normal term of type `T` is an opaque factor of degree one.
  Coefficients are residues modulo `2^w`; like monomials combine and a zero
  coefficient disappears. The polynomial is rendered canonically: monomials in
  order of degree and then of their factors, those with a coefficient of at
  most `2^(w-1)` added and the others subtracted with their magnitude, the
  constant last. Two's-complement addition, subtraction and multiplication are
  the ring's operations whatever the signedness, so every commutative-ring
  identity holds of them exactly; order is not cancellative under wrapping, so
  nothing crosses a comparison. At `@Z` the ring is the integers themselves:
  coefficients and the constant are exact integers, a positive coefficient is
  added and a negative one subtracted with its magnitude, and a coefficient or
  constant whose magnitude would leave `2^127 - 1` rejects the evidence. Nothing
  crosses a comparison at `@Z` either.
- **`not`**: `not(lit b) = lit(1 - b)`, `not(not(c)) = c`.
- **`select`**: a literal condition selects its operand; equal operands collapse
  to one; `select(not(c), t, f) = select(c, f, t)`.
- **`eq`, `ne`**: `a = b` exactly when `a - b` is zero in the ring, so `eq` is
  stated of the difference polynomial `p`. If `p` is a constant the result is
  the literal it decides; otherwise it is `eq(r, 0)` where `r` is whichever of
  the renderings of `p` and `-p` comes first in term order. `ne(a, b)` is
  `not(eq(a, b))`.
- **Order**: `gt(a, b) = lt(b, a)`, `le(a, b) = not(lt(b, a))`,
  `ge(a, b) = not(lt(a, b))`. `lt(a, b)` folds only where the type decides it:
  two literals by their values, `a` identical to `b` to 0, and for a machine
  type `b = min(T)` to 0 and `a = max(T)` to 0. `@Z` has no least or greatest
  value, so there only the first two fold.
- **Representability**: two literal operands are decided by their exact result;
  otherwise the operands of `add_fits` and `mul_fits` are put in term order.
- **`quot`, `rem`**: folded only where the total definition decides the value:
  a literal divisor of 0 (`quot` is 0, `rem` the dividend), two literals, a
  literal dividend of 0, a divisor of 1 (`quot` the dividend, `rem` 0), and a
  divisor of `-1` (`quot` is `sub_wrap(0, a)`, which wraps the least value to
  itself, and at `@Z` is the exact negation, and `rem` is 0). Two literals at
  `@Z` whose quotient would leave `2^127 - 1` are left unfolded.
- **`convert`** of a literal is the wrapped literal: into `@Z` the literal's
  own value, into a machine type its wrap.

`fnorm` (RFC 0030) folds a float primitive whose operands are all literals,
float literals or, for `fof_int`, an integer literal, to its value: a float
result is the literal of its encoding and a `u1` or integer result the integer
literal. The value is computed on the encodings with integers below 2^128, by
the algorithm `formal/rocq/FloatKernel.v` states and proves equal to
`FloatOps.v`'s for every primitive (section 17), never by the host's
floating-point arithmetic (`TRUST.md` TCB-CORE-008). Otherwise the operands of
`fadd` and `fmul` are put in term order, and nothing else is rewritten. A float
term is never read as a polynomial: `x + 0 = x` fails at `x = -0`, `x - x = 0`
at an infinity and at NaN, reassociation and distribution fail by rounding, and
`x == x` fails at NaN.

The **term order** (`compare`) is structural and total: by former, then a
variable's index, a literal's type and value, a call's definition id and
arguments, a primitive's operation, type and arguments, an observation's
printed domain, position and arguments, a float literal's format and
encoding, and a float primitive's operation, type and arguments. Because
printed types are distinct for distinct types (section 2), two terms compare
equal only when they are identical. Nothing in the order depends on an
address, a hash or construction history.

Normalization of the operands of an equality is what `refl` decides, and is
bounded by `max_normalization_steps` (one step per unfolding, primitive and
polynomial operation), `max_term_depth`, `max_polynomial_terms` and
`max_monomial_degree`. Exhausting a bound rejects the evidence.

---

## 10. Evidence and the checking judgment

The [typed Law certificate](rfcs/0050-typed-law-replay.md) is a reduction
to this judgment. The core syntax and its nineteen rules are unchanged.
For structural sequents, after the token prefix of universal introductions
the proof must consist
of hypotheses, implication introduction and elimination, conjunction
introduction and projection, disjunction introduction and elimination and
falsity elimination. Rule 13 requires the disjunction and both implications
to the same goal. Each of the three proofs must itself be structural.
For a typed `cases` reduction the checker enumerates every constructor
of each used nominal data slot. It rebuilds the conjunction of specialized
implications and checks its proof under the same structural restriction.
In a successor arm all premises concern the successor, and the predecessor
is arbitrary. No induction hypothesis is available.
`TypedLawReplay.typed_replay_sound` proves that a checked proof in this
fragment survives arbitrary propositional interpretations of its atoms.
Correspondence between a source telescope and these atoms is a separate
obligation of the certificate verifier. A reference to a prior typed Law
requires the prior proof and the proof of its substituted premises.
The private replay document includes the original certificate bytes
for every typed entry. For direct propositional declarations the
extracted `pure_check` verifies the connective tree, ordered premises,
scope and token assignment against the actual kernel goal. The
`propositional_execution_sound` theorem recovers the source formula for
every valuation of the proposition slots. This starts at the decoded
logical tree. The canonical reader and the private transport still
determine which source bytes are presented to the checker.
For propositional applications, `pure_apply` reconstructs the conclusion
and all premises by simultaneous substitution in the earlier declaration.
It checks the proof goal against the caller's premises implying the
specialized conjunction. `pure_apply_sound` uses validity of the earlier
Law at every valuation. Only an entirely successful typed prefix can
supply that Law. The table of declarations is local to one document.
For flat calls on rigid parameters, `eq_check` checks the ordered
context, both tuples, the common operation and the reduction below
the token prefix. Each equation in a path must start where the
previous one ended. The receiver of an `exact` proof checks the
actual slots and the whole requested result with `eq_apply`, then
discharges each specialized premise. The single-equation case uses
`rigid_check` and `rigid_apply`. For a proposition rule with the same
single parameter as premise and conclusion, `eq_fact` checks the
entire equality as an argument and the conjunction from truth.
The execution theorems start at the decoded declaration. Other
projections still rely on native reconstruction of the typed certificate.
When a type argument is implicit, recover it only from checked argument
types. Each candidate from a dependent pair, function or lambda must
be well scoped in the caller before opening the signature's parameters.
Compare the whole instantiated signature, including indices and result.
Neither the desired conclusion nor a local index can supply an outer type.
An input or output of a dependent signature can be an operation.
Substitute earlier actuals throughout its argument and result types.
When inferring an outer type parameter, descend through matching
function signatures and reject any candidate containing their local
indices. Recheck the complete specialized type before application.
The `indexed_operation_substitution` and `indexed_return_substitution`
lemmas preserve the common index. The execution theorem for a returned
operation requires a component projection at that same index.

The structural `components` edge adds projections of pair slots in
the common telescope to the available quantifier instances. Reconstruct
the second type at that slot's first projection before comparing the
domain. Reject this edge without a matching instance. The original
quantifier stays in the disjunction for existential introduction and
in the conjunction for universal elimination. The equivalence and its
dependent specialization are proved in `TypedLawReplay` by
`component_projection_sound` and `component_projection_pair`.

The structural `unpack` edge opens existential premises below
conjunctions. The two sides retain independent slots and all domain
conditions. Each opened subtree is weakened over the other side's
witnesses before reconstructing the conclusion. `witness_block_fresh`
requires a conclusion independent of the block. The extracted audit
uses the original checked proof under each interpretation of its atoms.

The structural `supply` edge carries one complete application alongside
the proof edge. Check the tree in the opened context. Its leaves must
be references or natural zero. A referenced slot can carry one total
projection of a pair field, restricted value or sequence length.
For a dependent second field, use the same receiver for both projections.
For a dictionary, resolve the field ordinal on the specified receiver
and specialize its declaration with the receiver's actual parameters.
Require a value for `member` or the full argument list for `invoke`.
Neither form introduces an equation from the dictionary.
For `reapply`, check the complete producing call and the positive
arity of the next argument list. Only within a validated witness
tree, reconstruct the internal application with its full head before
type inference and duplicate detection. A raw internal application
remains invalid on input. The `supplied_reapplication` and
`supplied_reapplication_substitution` lemmas cover both stages.
Rebuild the range or predicate from the original slot. An element read
cannot be introduced by this rule. Infer each argument and the result by
the ordinary call rules. Require an ordinary result at the exact
quantified domain, a fresh candidate within the shared limit, and the
same checked property as for a collected application. Only the producer
searches for the term. The `supplied_substitution` and `supplied_instances`
lemmas cover its interpretation and the two quantifier polarities.

The structural `branches` edge splits a positive conjunction, an
equivalence in both directions or an implication with a disjunctive
premise. Universal and implication prefixes remain in each child.
Reconstruct at most eight leaves. Each starts with independent guards,
hypotheses, relations and atom numbering. Conjoin the results under
the largest required token prefix. By `branch_tree_sound` the uniform
proof can be interpreted separately for each leaf. Opening an empty
domain cannot make an unrelated branch vacuous.

The structural `combined` edge first checks the original direct or
earlier application. Its ordinal selects whether to perform finite
projection before splitting. Reconstruct the leaves from left to right,
open conjunctive witnesses and check pair components and any explicitly
supplied call in the current leaf. Reject unused records, out-of-order
ordinals and a plan using fewer than two projection kinds. The same
eight-leaf bound applies. `combined_sound` composes finite projection,
splitting, universal introduction, witness elimination and instance
equivalence under the checked proof's uniform interpretation.

A structural `factors` certificate requires the four explicit monoid
equations and either two insertion equalities or the two defining
equations of an iteration. The verifier checks the permutation under
the same operation and identity. The induction belongs to the proof of
this reduction in `TypedLawReplay.product_iteration`. No predecessor
hypothesis is available in the evidence supplied by the producer.

The structural `law 1` projection checks both arms of a choice under
their guards. A Boolean reflection requires both implications for the
same expression. [RFC 0053](rfcs/0053-parametric-collections.md)
describes the positive occurrences that can use this reduction.

The `finite` edge in [RFC 0052](rfcs/0052-finite-index-domains.md)
wraps a structural `law 0` proof or application. For an application,
reconstruct the earlier premises at the actual arguments before
projecting. A quantified property that depends on the finite index
keeps that binder. Otherwise check the body in the smaller scope and
require the natural nonemptiness guard for an existential. The source
and rewritten propositions are equivalent in both polarities by
`TypedLawReplay.finite_symbolic_sound` given the projection relation.
`finite_symbolic_execution_sound` connects it to the checked sequent.
The separate `finite_unit` edge additionally recognizes natural
`n < 1` and `1 <= n` as emptiness and nonemptiness. Replay requires
both a finite quantifier and a matching comparison in the specialized
sequent. The original `finite` edge retains its original comparisons.
The correspondence of the native traversal with this relation remains
a separate obligation.

The concrete scalar variants have no abstract tokens. Rebuild the closed
first-order sequent from the checked relation and lift declarations or
from arbitrary scalar observations of the checked source expressions.
Applications of the same operation at comparable scalar tuples supply
implications from equal arguments to equal results. In a mixed tuple,
use the original ordered hypotheses to check each non-scalar coordinate
by identity or an equality path. Keep each scalar comparison in the
guard. The certificate uses `numeric 1` to allocate argument slots for
mixed tuples. The existing `numeric 0` keeps those calls opaque. Other
ordinals are invalid. No decision procedure for abstract equality or
arbitrary propositions is assumed. For structural
collection observations require the original equality and membership
proofs together with the observation's own definedness checks.
The kernel checks ordinary core evidence for each sequent. The extracted
checker requires `TypedLawReplay.scalar_goal` and checks the same proof.
SCHEMA-039 equivalence and independence are separate obligations.

The concrete `residue` certificate retains the original equation and
selects one scalar equality for kernel replay. The verifier checks
the reduction described in [RFC 0050](rfcs/0050-typed-law-replay.md)
at a single divisor. A scalar existential always retains its domain
guards. When a dependent property is specialized at an actual,
replay checks the equality to that actual and the specialized property.
None of these certificate tags is a primitive proof constructor.

```text
e ::= refl
    | forall_intro(T, e)                     | forall_elim(P, e, t)
    | hyp(k)
    | implies_intro(P, e)                    | implies_elim(P, e1, e2)
    | eq_elim(T, a, b, C, e1, e2)
    | cond_elim(T, c, t, f, M, e1, e2)
    | linear(F1:e1, ..., Fn:en; certificate)
    | and_intro(e1, e2)                      | and_elim(P, e, side)
    | or_intro(e, side)                      | or_elim(P, e, e1, e2)
    | false_elim(e)
    | unsigned_induction(T, e1, e2)
    | exists_intro(T, t, P, e)               | exists_elim(P, e1, e2)
    | float_fact(k, ts)                      | int_fact(k, ts)
```

An elimination restates the proposition it eliminates from (`P` in
`forall_elim`, `implies_elim`, `and_elim`, `or_elim` and `exists_elim`), because
nothing else in
the evidence records it. A restatement is checked, never believed: it must be
well formed, the evidence must establish it, and what the rule derives from it
must be the goal.

The judgment `Σ; Γ; H ⊢ e : P` (`check_under`) has `Γ` the binder types as in
section 5 and `H` the hypotheses: each a proposition together with the number of
binders `|Γ|` when it was introduced. `check(Σ, P, e)` first requires
`Σ; [] ⊢ P prop` and then `Σ; []; [] ⊢ e : P`: nothing is assumed to begin with,
and every premise a proof uses was introduced by the proof itself. Each step of
the judgment descends at most `max_term_depth` levels.

Propositions are compared by structural equality (`==`), never up to
definitional equality. Only two things normalize: `refl`, the two sides of the
equality it closes, and the arithmetic translation of rule 9, the terms of the
facts and goal it states as constraints.

---

## 11. The rules

The checker dispatches first on the elimination and structural forms, which
close a goal of any shape, and then on the goal for the introduction forms. Any
other combination is rejected.

```text
                 nf(a) and nf(b) identical
(1) refl         ---------------------------
                 Γ; H ⊢ refl : Eq(T, a, b)

                 Γ ⊢ Eq(T, a, b) prop    Γ; H ⊢ e1 : Eq(T, a, b)
                 Γ, T ⊢ C prop           Γ; H ⊢ e2 : C[b]         C[a] = P
(2) eq_elim      --------------------------------------------------------
                 Γ; H ⊢ eq_elim(T, a, b, C, e1, e2) : P

                 T = T'    Γ, T; H ⊢ e : Q
(3) forall_intro ---------------------------------------
                 Γ; H ⊢ forall_intro(T, e) : Forall(T', Q)

                 Γ ⊢ Forall(T, Q) prop    Γ; H ⊢ e : Forall(T, Q)
                 Γ ⊢ t : T                Q[t] = P
(4) forall_elim  ---------------------------------------------------
                 Γ; H ⊢ forall_elim(Forall(T, Q), e, t) : P

                 A = A'    Γ; H, (A, |Γ|) ⊢ e : B
(5) implies_intro -------------------------------------
                 Γ; H ⊢ implies_intro(A, e) : A' -> B

                 Γ ⊢ A -> B prop    Γ; H ⊢ e1 : A -> B    Γ; H ⊢ e2 : A    B = P
(6) implies_elim --------------------------------------------------------------
                 Γ; H ⊢ implies_elim(A -> B, e1, e2) : P

                 k < |H|    (A, n) = H[|H|-1-k]    shift(A, |Γ| - n, 0) = P
(7) hyp          -----------------------------------------------------------
                 Γ; H ⊢ hyp(k) : P

                 T integer    Γ ⊢ select(c, t, f) : T    Γ, T ⊢ M prop
                 M[select(c, t, f)] = P
                 Γ; H ⊢ e1 : pred(c, true) -> M[t]
                 Γ; H ⊢ e2 : pred(c, false) -> M[f]
(8) cond_elim    ----------------------------------------------
                 Γ; H ⊢ cond_elim(T, c, t, f, M, e1, e2) : P

                 P is Eq(...) or False    n <= max_arithmetic_facts
                 each Fi is Eq(...), Γ ⊢ Fi prop, Γ; H ⊢ ei : Fi
                 certificate refutes system(F1..Fn; not P)          (sections 12, 13)
(9) linear       -------------------------------------------------------------
                 Γ; H ⊢ linear(F1:e1, ..., Fn:en; certificate) : P

                 Γ; H ⊢ e1 : A    Γ; H ⊢ e2 : B
(10) and_intro   -------------------------------
                 Γ; H ⊢ and_intro(e1, e2) : A && B

                 Γ ⊢ A && B prop    Γ; H ⊢ e : A && B    (side ? B : A) = P
(11) and_elim    ------------------------------------------------------------
                 Γ; H ⊢ and_elim(A && B, e, side) : P

                 Γ; H ⊢ e : (side ? B : A)
(12) or_intro    ----------------------------------
                 Γ; H ⊢ or_intro(e, side) : A || B

                 Γ ⊢ A || B prop    Γ; H ⊢ e : A || B
                 Γ; H ⊢ e1 : A -> P    Γ; H ⊢ e2 : B -> P
(13) or_elim     ------------------------------------------
                 Γ; H ⊢ or_elim(A || B, e, e1, e2) : P

                 Γ; H ⊢ e : False
(14) false_elim  ------------------------
                 Γ; H ⊢ false_elim(e) : P

                 T = T' = int(w, unsigned)
                 Γ; H ⊢ e1 : Q[lit(T, 0)]
                 Γ; H ⊢ e2 : Forall(T, pred(lt(T, #0, lit(T, max(T))), true)
                                         -> Q -> shift(Q, 1, 1)[add_wrap(T, #0, lit(T, 1))])
(15) unsigned_induction ---------------------------------------------------------
                 Γ; H ⊢ unsigned_induction(T, e1, e2) : Forall(T', Q)

                 Γ ⊢ Exists(T, Q) prop    Exists(T, Q) = P
                 Γ ⊢ t : T                Γ; H ⊢ e : Q[t]
(16) exists_intro --------------------------------------
                 Γ; H ⊢ exists_intro(T, t, Q, e) : P

                 Γ ⊢ Exists(T, Q) prop    Γ; H ⊢ e1 : Exists(T, Q)
                 Γ; H ⊢ e2 : Forall(T, Q -> shift(P, 1, 0))
(17) exists_elim -----------------------------------------------
                 Γ; H ⊢ exists_elim(Exists(T, Q), e1, e2) : P

                 row(k, ts) = P
(18) float_fact  ------------------------------
                 Γ; H ⊢ float_fact(k, ts) : P

                 int_row(k, ts) = P
(19) int_fact    ------------------------------
                 Γ; H ⊢ int_fact(k, ts) : P
```

Notes on the rules:

- **`=` between propositions is structural equality.** In rules 2, 4, 6, 7, 8,
  11, 16 and 18 the conclusion is derived by the kernel and then compared with
  the goal; a producer that restates the wrong thing can only fail.
- **Hypotheses (7).** A hypothesis exists only because an enclosing
  `implies_intro` put it there, and it is restated for the binders introduced
  since. No rule admits a premise on its own.
- **Implication elimination (6), `or_elim` (13), `cond_elim` (8)** check both
  pieces of evidence in the context standing where the rule is applied.
- **`False` (14) has no introduction.** Evidence for it can come only from a
  hypothesis supposing it, from an elimination yielding it, or from linear
  arithmetic refuting its facts with no goal taking part (`TRUST.md`
  TCB-CORE-017). A goal of `False` is closed by `false_elim` only from evidence
  that already establishes `False`.
- **Unsigned induction (15).** Both premises are stated by the kernel itself
  (`induction_base`, `induction_step` in `kernel/src/proof.cpp`), never taken
  from the evidence, so evidence cannot weaken the step, drop its range premise
  or widen the hypothesis. In the step, `Q` under the new binder is `P(n)`
  because the new binder stands where the goal's did, and
  `shift(Q, 1, 1)[n + 1]` is `P(n + 1)`: the body is lifted past the new binder
  with its own variable kept as the hole, which is then filled with `n + 1`. The
  range premise `n < max(T)` means `n + 1` wraps nothing. The rule is sound
  because `T` has exactly the values `0..max(T)`, each reached from 0 by
  finitely many successor steps below the maximum (`FOUNDATIONS.md` 74). A
  signed machine type, an abstract value and an indexed domain have no principle and
  are refused (`SPEC.md` INDUCT-004).
- **Natural induction (15, guarded form).** For `T = T' = int(0, signed)`,
  the checker searches Q for the exact premise `pred(le(T, 0, #i), true)`,
  starting at index zero. It crosses only universal quantifiers (incrementing
  i) and implication conclusions (leaving i unchanged). Removing that one
  premise and keeping the surrounding structure gives the motive M.
  An absent guard rejects the evidence. The checker requires `M[0]` and
  `Forall(T, 0 <= #0 -> M -> shift(M, 1, 1)[#0 + 1])`. Addition here is
  mathematical. The premises establish M on the nonnegative integers by
  induction. For negative inputs Q holds because the removed premise is
  false on every path to it. See INDUCT-001 and RFC 0036.
- **Existential introduction (16).** The evidence names a concrete witness `t`;
  there is no other way to establish `Exists(T, Q)` (`SPEC.md` EXISTS-003,
  EXISTS-004). The
  existential is rebuilt from the restated binder and body, checked well formed
  and compared with the goal; the witness must have the binder's type; and `e`
  must establish the body with the witness in place of its variable. A false
  witness leaves `e` to establish a false instance, which it cannot.
- **Existential elimination (17).** The premise the consequence `e2` owes is
  stated by the kernel (`existential_premise` in `kernel/src/proof.cpp`) from
  the restated existential and the goal, never taken from the evidence. The goal
  is lifted past the new binder (`shift(P, 1, 0)`), so it cannot name the
  witness: `e2` must establish `P` for every value of `T` satisfying `Q`, and
  nothing that follows depends on which witness `e1` was built with. The rule
  is sound because `e1` supplies some value satisfying `Q` and `e2` applies to
  every such value (`FOUNDATIONS.md` 25, `SPEC.md` EXISTS-005).
- **Float facts (18).** The row is stated by the kernel from the table below,
  never taken from the evidence, and a `k` and `ts` with no row are refused.
  Each row is a closed proposition: its variables are bound by `Forall` and its
  premises are implications, so a proof instantiates it with `forall_elim` and
  discharges its premises with `implies_elim`. Each row transcribes one theorem
  of `formal/rocq/FloatOps.v` or `formal/rocq/FloatOrder.v`, and
  `formal/rocq/FloatFacts.v` proves every row
  true in every interpretation (`float_row_sound`). A row is added only with
  its proof, never because it is true of the reals.
- **Integer facts (19).** As rule 18, from the integer lemma table below
  (RFC 0033): the row is stated by the kernel, never taken from the evidence,
  a `k` and `ts` with no row are refused, and the goal must be the row
  exactly. `formal/rocq/IntFacts.v` proves every row true in every
  interpretation (`int_row_sound`). A row is added only with its proof.
- **Dispatch order.** Rules 2, 4, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18 and 19 are
  tried by the form of the evidence; rules 3, 5, 10, 12 and 1 by the form of the goal
  (`Forall`, `->`, `&&`, `||`, `Eq`). A goal of `False` or `Exists` reached with
  any other evidence is rejected.

**The float lemma table** (`float_row` in `formal/rocq/FloatFacts.v`). In the
rows, `T1(t)` is `Eq(u1, t, lit(u1, 1))` and `T0(t)` is
`Eq(u1, t, lit(u1, 0))`; `op(a, b)` is `fprim(op, float(F), [a, b])` and
`op(a)` is `fprim(op, float(F), [a])`; `∀1`, `∀2` and `∀3` are one, two and
three nested `Forall(float(F), ·)`, under which `x`, `y`, `z` are the binders
from the outermost (`x` is `#1` under two, `#2` under three); `+0` is
`flit(F, 0)`, `-0` is `flit(F, span)` and `ONE` is the literal of 1
(`0x3F800000`, `0x3FF0000000000000`); `->` nests to the right. `ts` is
`[float(F)]` for every row but 15, 16 and 50, which take
`[float(F), int(w, s)]`: any integer type for row 15, a machine type with
`w <= P` for row 16, and any machine type for row 50. There are 59 rows. No `k`
of 59 or more has a row (`float_rows` and `float_row_beyond` in
`FloatFacts.v`, `kFloatRows` in `kernel/include/cppl/kernel/floating.hpp`).
The native `mono` helper builds rows 13, 14 and 37 through 48 from the
conclusion outwards. It adds the comparison, the extra premises in reverse
order, then the three finiteness conditions before quantifying the variables.

| `k` | theorem | row |
| --- | --- | --- |
| 0 | `fadd_comm` | `∀2 Eq(float(F), fadd(x, y), fadd(y, x))` |
| 1 | `fmul_comm` | `∀2 Eq(float(F), fmul(x, y), fmul(y, x))` |
| 2 | `fadd_nan_l` | `∀2 T1(is_nan(x)) -> T1(is_nan(fadd(x, y)))` |
| 3 | `fadd_nan_r` | `∀2 T1(is_nan(y)) -> T1(is_nan(fadd(x, y)))` |
| 4, 5 | `fmul_nan_l`, `fmul_nan_r` | rows 2 and 3 with `fmul` |
| 6, 7 | `fdiv_nan_l`, `fdiv_nan_r` | rows 2 and 3 with `fdiv` |
| 8 | `fadd_finite_not_nan` | `∀2 T1(is_finite(x)) -> T1(is_finite(y)) -> T0(is_nan(fadd(x, y)))` |
| 9 | `fmul_finite_not_nan` | row 8 with `fmul` |
| 10 | `fdiv_finite_not_nan` | `∀2 T1(is_finite(x)) -> T1(is_finite(y)) -> T0(feq(y, +0)) -> T0(is_nan(fdiv(x, y)))` |
| 11 | `fmul_one_r` | `∀1 T1(is_finite(x)) -> Eq(float(F), fmul(x, ONE), x)` |
| 12 | `fadd_zero_r` | `∀1 T1(is_finite(x)) -> T0(feq(x, +0)) -> Eq(float(F), fadd(x, +0), x)` |
| 13 | `fadd_monotone` | `∀3 T1(is_finite(x)) -> T1(is_finite(y)) -> T1(is_finite(z)) -> T1(fle(x, y)) -> T1(fle(fadd(x, z), fadd(y, z)))` |
| 14 | `fmul_monotone` | `∀3 T1(is_finite(x)) -> T1(is_finite(y)) -> T1(is_finite(z)) -> T1(fle(+0, z)) -> T1(fle(x, y)) -> T1(fle(fmul(x, z), fmul(y, z)))` |
| 15 | `of_int_monotone` | `Forall(int(w, s), Forall(int(w, s), T1(le(int(w, s), #1, #0)) -> T1(fle(fof_int(#1), fof_int(#0)))))` |
| 16 | `of_int_exact` | `Forall(int(w, s), Eq(int(w, s), fprim(ftrunc, int(w, s), [fof_int(#0)]), #0))` |
| 17 | `flt_irrefl` | `∀1 T0(flt(x, x))` |
| 18 | `flt_trans` | `∀3 T1(flt(x, y)) -> T1(flt(y, z)) -> T1(flt(x, z))` |
| 19 | `fle_total` | `∀2 T0(is_nan(x)) -> T0(is_nan(y)) -> T1(fle(x, y)) \|\| T1(fle(y, x))` |
| 20 | `feq_nan_l` | `∀2 T1(is_nan(x)) -> T0(feq(x, y))` |
| 21 | `feq_nan_r` | `∀2 T1(is_nan(y)) -> T0(feq(x, y))` |
| 22 | `feq_zeros` | `T1(feq(+0, -0))`, with no binder |
| 23 | `finite_not_nan` | `∀1 T1(is_finite(x)) -> T0(is_nan(x))` |
| 24 | `finite_not_inf` | `∀1 T1(is_finite(x)) -> T0(is_inf(x))` |
| 25 | `not_nan_inf_finite` | `∀1 T0(is_nan(x)) -> T0(is_inf(x)) -> T1(is_finite(x))` |
| 26 | `finite_between` | `∀3 T1(is_finite(x)) -> T1(is_finite(y)) -> T1(fle(x, z)) -> T1(fle(z, y)) -> T1(is_finite(z))` |
| 27 | `fneg_is_nan` | `∀1 Eq(u1, is_nan(fneg(x)), is_nan(x))` |
| 28, 29 | `fneg_is_inf`, `fneg_is_finite` | row 27 with `is_inf`, `is_finite` |
| 30 | `fneg_antitone` | `∀2 T1(fle(x, y)) -> T1(fle(fneg(y), fneg(x)))` |
| 31 | `flt_feq` | `∀2 T1(flt(x, y)) -> T0(feq(x, y))` |
| 32 | `flt_feq_sym` | `∀2 T1(flt(x, y)) -> T0(feq(y, x))` |
| 33 | `fle_trans` | `∀3 T1(fle(x, y)) -> T1(fle(y, z)) -> T1(fle(x, z))` |
| 34 | `fle_flt_trans` | `∀3 T1(fle(x, y)) -> T1(flt(y, z)) -> T1(flt(x, z))` |
| 35 | `flt_fle_trans` | `∀3 T1(flt(x, y)) -> T1(fle(y, z)) -> T1(flt(x, z))` |
| 36 | `flt_fle` | `∀2 T1(flt(x, y)) -> T1(fle(x, y))` |
| 37 | `fadd_monotone_r` | `MONO(; fadd(z, x), fadd(z, y))` |
| 38 | `fsub_monotone_l` | `MONO(; fsub(x, z), fsub(y, z))` |
| 39 | `fsub_antitone_r` | `MONO(; fsub(z, y), fsub(z, x))` |
| 40 | `fmul_monotone_r` | `MONO(T1(fle(+0, z)); fmul(z, x), fmul(z, y))` |
| 41 | `fmul_antitone_l` | `MONO(T1(fle(z, +0)); fmul(y, z), fmul(x, z))` |
| 42 | `fmul_antitone_r` | `MONO(T1(fle(z, +0)); fmul(z, y), fmul(z, x))` |
| 43 | `fdiv_monotone_l` | `MONO(T1(flt(+0, z)); fdiv(x, z), fdiv(y, z))` |
| 44 | `fdiv_antitone_l` | `MONO(T1(flt(z, +0)); fdiv(y, z), fdiv(x, z))` |
| 45 | `fdiv_antitone_r` | `MONO(T1(fle(+0, z)), T1(flt(+0, x)); fdiv(z, y), fdiv(z, x))` |
| 46 | `fdiv_monotone_r` | `MONO(T1(fle(z, +0)), T1(flt(+0, x)); fdiv(z, x), fdiv(z, y))` |
| 47 | `fdiv_antitone_r_neg` | `MONO(T1(fle(+0, z)), T1(flt(y, +0)); fdiv(z, y), fdiv(z, x))` |
| 48 | `fdiv_monotone_r_neg` | `MONO(T1(fle(z, +0)), T1(flt(y, +0)); fdiv(z, x), fdiv(z, y))` |
| 49 | `fsub_fadd` | `∀2 Eq(float(F), fsub(x, y), fadd(x, fneg(y)))` |
| 50 | `of_int_finite` | `Forall(int(w, s), T1(is_finite(fof_int(#0))))` |
| 51 | `feq_refl` | `∀1 T0(is_nan(x)) -> T1(feq(x, x))` |
| 52 | `feq_sym` | `∀2 T1(feq(x, y)) -> T1(feq(y, x))` |
| 53 | `feq_fle` | `∀2 T1(feq(x, y)) -> T1(fle(x, y))` |
| 54 | `fle_antisym` | `∀2 T1(fle(x, y)) -> T1(fle(y, x)) -> T1(feq(x, y))` |
| 55 | `not_flt_fle` | `∀2 T0(is_nan(x)) -> T0(is_nan(y)) -> T0(flt(x, y)) -> T1(fle(y, x))` |
| 56 | `not_fle_flt` | `∀2 T0(is_nan(x)) -> T0(is_nan(y)) -> T0(fle(x, y)) -> T1(flt(y, x))` |
| 57 | `fle_not_nan_l` | `∀2 T1(fle(x, y)) -> T0(is_nan(x))` |
| 58 | `fle_not_nan_r` | `∀2 T1(fle(x, y)) -> T0(is_nan(y))` |

Here `fof_int(t)` is `fprim(fof_int, float(F), [t])` and `le(T, a, b)` is
`prim(le, T, a, b)`. `MONO(P1, ..., Pn; a, b)` is
`∀3 T1(is_finite(x)) -> T1(is_finite(y)) -> T1(is_finite(z)) -> P1 -> ... -> Pn -> T1(fle(x, y)) -> T1(fle(a, b))`:
the monotonicity rows hold of finite operands only, and the divisor of rows 45
to 48 has one strict sign, since `z / +0` and `z / -0` are infinities of
opposite signs. Row 50 holds because the largest machine integer, below
`2^64`, is far below the largest finite binary32 value; it is not stated at
`@Z`, whose integers can be large enough to round to an infinity.
Rows 51 through 58 use IEEE comparison. In particular, row 54 concludes
`feq`, which relates the two signed zeros. Rows 55 and 56 require the
exclusion of NaN for both operands.

**The integer lemma table** (`int_row` in `formal/rocq/IntFacts.v`, RFC 0033).
Each row takes a single integer type. Rows 0 through 5 apply to signed
machine types, rows 6 through 8 to unsigned machine types, and rows 9
through 11 to both, except that row 11 does not apply to the signed type of
width 1. Machine widths range from 1 through 64. Rows 4, 5 and 9 through 11
also apply to `@Z`.
No `k` of 12 or more has a row (`int_rows` and
`int_row_beyond` in `IntFacts.v`, `kIntRows` in
`kernel/include/cppl/kernel/integer_facts.hpp`). With `T` that type, `T1` and
`T0` as above, `op(a, b)` is `prim(op, T, [a, b])` and `lit(v)` is
`lit(T, v)`; `∀1` binds `x` (#0), `∀2` binds `x` (#1) and `d` (#0), and `∀3`
binds `#2`, `#1` and `#0`, named per row.

| Row | Name | Statement |
| --- | --- | --- |
| 0 | `quot_mul_fits_dividend` | `∀2 T0(eq(x, lit(min(T)))) -> T1(mul_fits(quot(x, d), d))` |
| 1 | `quot_mul_fits_divisor` | `∀2 T0(eq(d, lit(-1))) -> T1(mul_fits(quot(x, d), d))` |
| 2 | `mul_fits_toward_zero_nonneg` | `∀3 (a, c, b) T1(le(lit(0), a)) -> T1(le(a, c)) -> T1(mul_fits(c, b)) -> T1(mul_fits(a, b))` |
| 3 | `mul_fits_toward_zero_nonpos` | `∀3 (a, c, b) T1(le(a, lit(0))) -> T1(le(c, a)) -> T1(mul_fits(c, b)) -> T1(mul_fits(a, b))` |
| 4 | `quot_antitone_divisor_nonneg` | `∀3 (x, d, e) T1(le(lit(0), x)) -> T1(lt(lit(0), d)) -> T1(le(d, e)) -> T1(le(quot(x, e), quot(x, d)))` |
| 5 | `quot_antitone_divisor_nonpos` | `∀3 (x, d, e) T1(le(x, lit(0))) -> T1(lt(lit(0), d)) -> T1(le(d, e)) -> T1(le(quot(x, d), quot(x, e)))` |
| 6 | `quot_mul_fits_unsigned` | `∀2 T1(mul_fits(quot(x, d), d))` |
| 7 | `mul_fits_smaller` | `∀3 (a, c, b) T1(le(a, c)) -> T1(mul_fits(c, b)) -> T1(mul_fits(a, b))` |
| 8 | `quot_antitone_unsigned` | `∀3 (x, d, e) T1(lt(lit(0), d)) -> T1(le(d, e)) -> T1(le(quot(x, e), quot(x, d)))` |
| 9 | `quot_rem` | `∀2 Eq(T, add_wrap(mul_wrap(quot(x, d), d), rem(x, d)), x)` |
| 10 | `rem_self` | `∀1 Eq(T, rem(x, x), lit(0))` |
| 11 | `quot_self` | `∀1 T0(eq(x, lit(0))) -> Eq(T, quot(x, x), lit(1))` |

Rows 0 and 1 hold because the quotient by `d` other than zero stays in range
unless it is `min(T) / -1`, and its product with `d` lies between zero and
`x`; at `d = 0` the quotient is 0. Rows 4 and 5 compare floor quotients of
`|x|`. Linear arithmetic reads a quotient by an unknown as an unknown
(section 12), so these rows are what relates it to its operands.

Rows 6, 9 and 10 hold even at zero in the total core operations, where the
quotient is zero and the remainder is the dividend. Row 9 uses wrapping
operations, including for the least signed integer divided by −1.
Row 11 excludes zero, whose quotient by itself is 0, and is not stated at
the signed type of width 1, which has no 1: there `-1 / -1` wraps to `-1`.
Executable C++ division and remainder still require a nonzero divisor and
a representable quotient.

---

## 12. Linear arithmetic

Rule 9 translates its facts and the negation of its goal into a system of
integer linear constraints (`arithmetic_system` in `kernel/src/linear.cpp`)
whose integer solutions include every machine valuation that makes the facts
true and the goal false. The translation is the kernel's; the producer supplies
only the certificate.

For proof search, `kernel/derived/arithmetic_prefix.cpp` uses the same
`Builder` in `kernel/include/cppl/kernel/linear_builder.hpp`. A checkpoint
owns the ordered system and the variable, value, division and range tables
after a successful fact. The depth budget is restored between facts.
Reuse requires identical definitions, binders, limits and prefix facts.
The producer checks the remaining inputs before translation and negates
each goal on a private copy. Search charges the whole question, including
the reused prefix. Certificate checking always starts with an empty builder.

**Variables.** A *value* variable stands for the machine value of a product of
opaque factors (a monomial of section 9) at an integer type `T`, and is
constrained to `range(T)`; at `@Z`, whose range is every integer, it is
constrained by nothing. A *wrap* variable stands for the integer number of
multiples of `2^w` separating a polynomial read over the integers from the
machine value it denotes. The same normal term at the same type always gets the
same variable.

**Values.** `value(t, T)` normalizes `t`, reads it as a polynomial of `T` and
states:

- a constant polynomial: its value;
- a single monomial with coefficient 1 and no constant: its value variable;
- otherwise: `Σ ci·vi + c0 - 2^w·k`, where each `ci` is the coefficient's
  representative closest to zero, `vi` the monomial's value variable, `k` a
  fresh wrap variable, and the whole is constrained to `range(T)`, which pins
  `k`. This is exact for two's-complement arithmetic: the machine value is the
  integer reading reduced into the type.

At `@Z` the polynomial is the value: anything but a constant or a single
monomial with coefficient 1 states `Σ ci·vi + c0` with the exact coefficients,
with no wrap variable and no constraint.

**Facts.** A fact `Eq(T, a, b)` states `value(a) = value(b)` as two
inequalities, except at `u1` when one side normalizes to a literal, where it
states that the other side's condition *evaluates* to that literal:

- a literal condition states nothing, or `1 <= 0` when it is the wrong literal;
- `not(c)` flips what is stated of `c`;
- `lt`, `le`, `gt`, `ge` state the order of the operands' values (`a + 1 <= b`
  and so on) or its negation; `eq` states equality and `ne` the disjunction
  `a + 1 <= b  ∨  b + 1 <= a`, and the reverse when negated;
- a representability test whose exact result is linear (a sum, a difference, or
  a product with a constant factor) states that result within `range(T)`, or
  when false the disjunction of below `min(T)` and above `max(T)`; a product of
  two unknowns is decided only where the ranges its operands always lie in (a
  value's type, or the narrower type a widening conversion took it from) keep
  every product within the type, in which case holding states nothing and
  failing states `1 <= 0`;
- any other condition is a `u1` value equal to 1 or to 0.

**The negated goal.** `False` states nothing: the facts alone must be refuted.
`Eq(T, a, b)` states the negation of what the corresponding fact would state:
`value(a) ≠ value(b)` as a disjunction, or at `u1` with a literal side, that the
condition evaluates to the other literal.

**RFC 0019 primitives as factors.** When a value variable's single factor is a
`convert` or a `quot`/`rem`, what defines it is stated once:

- `convert` to `T` of an operand of type `S`: if `range(S)` is within
  `range(T)` the value equals the operand's (and the variable's range is
  recorded as `range(S)` for the product rule above); otherwise the value is the
  operand's minus `2^w·k` for a fresh wrap variable `k`. Into `@Z` the value
  equals the operand's, its range recorded as `range(S)` when `S` is a machine
  type; from `@Z` into a machine type it is the operand's minus `2^w·k`, where
  nothing bounds `k` but the range of `T` the value variable keeps (the wrap
  variable's producer hint is the empty interval, lowest 1 and highest 0).
- `quot`/`rem` by a constant `c` with `|c| >= 2`: `dividend = c·q + r`,
  `r <= |c| - 1`, and for a signed type, `@Z` included, `r >= -(|c| - 1)` and
  `r` of the sign of the dividend (two disjunctions). The quotient cannot leave
  the type.
- For `quot`/`rem` by an unknown divisor `d`, the builder first emits
  `d <= 0 ∨ r <= d - 1`. For unsigned operands it then emits `r <= dividend`.
  For signed operands, including `@Z`, it appends the following disjunctions
  in order, followed by the two sign constraints on the dividend and `r`.
  - `d <= 0 ∨ r >= 1 - d`
  - `d >= 0 ∨ r <= -d - 1`
  - `d >= 0 ∨ r >= d + 1`

  Negation acts on the linear expression over integers, so the bounds also
  apply at the least signed machine value. At zero all magnitude guards hold
  and the total core remainder equals the dividend. The quotient stays unknown.

Every constraint is implied by the machine semantics of section 4 for the
valuation it describes, so a system with no integer solution means no machine
valuation makes the facts true and the goal false. `formal/rocq/Linear.v`
proves this of a model of the translation (section 17).

**Floats** (RFC 0030) never enter the translation. Rule 9 translates only
equalities at an integer type, so a fact or a goal `Eq(float(F), a, b)`, like
an equality at any other type that is not an integer type, makes it refuse the
whole step. A `u1` term a float primitive builds, such as `flt(x, y)`, is an
opaque factor like any other `u1` term, with a value variable in `{0, 1}`, so
linear arithmetic combines Boolean facts about floats and never their values.

---

## 13. Certificate checking

A certificate refutes a system by a tree whose leaves are Farkas combinations.
The checker (`refutes`) keeps the *standing* constraints — the system's own and
those added by the splits and cases above the node — and accepts:

- **`FarkasSum`**: a non-empty list of `(position, multiplier)` naming standing
  constraints in strictly increasing position, each multiplier positive. The
  weighted sum of the constraints `Σ mi·(ei <= 0)` must have every variable's
  coefficient zero and a positive constant: then the constraints cannot hold
  together.
- **`IntegerSplit`**: an integer linear form `f` (variables in strictly
  increasing order, each once, each with a non-zero 64-bit coefficient) and two
  certificates, one checked with `f <= 0` added and one with `f >= 1`
  (`-f + 1 <= 0`) added. Every integer assignment satisfies one of the two.
- **`DisjunctionCases`**: a disjunction of the system named by its index and two
  certificates, one checked with each member added.

All arithmetic is 128-bit and overflow-checked; an overflow rejects. A
certificate has at most `max_certificate_nodes` nodes and nests at most
`max_term_depth` deep (`TRUST.md` TCB-CORE-006, TCB-CORE-009). The search that
finds certificates (`compiler/refutation`, Fourier–Motzkin elimination with
integer splits) is untrusted: when it finds nothing the claim is unproven, never
refuted (`SPEC.md` CASE-015).

---

## 14. Limits and resource failure

| Limit (`CoreLimits`)       | Default   | Bounds                                               |
| -------------------------- | --------- | ---------------------------------------------------- |
| `max_normalization_steps`  | `2^20`    | unfoldings and polynomial work in one normalization  |
| `max_term_depth`           | 512       | nesting of terms, propositions, evidence, certificates |
| `max_polynomial_terms`     | 256       | monomials in one polynomial                          |
| `max_monomial_degree`      | 64        | factors in one monomial                              |
| `max_arithmetic_facts`     | 256       | facts one arithmetic step uses                       |
| `max_certificate_nodes`    | `2^14`    | nodes in one certificate                             |

Types are bounded separately (section 2), and so are the values of `@Z` the
kernel holds: magnitude at most `2^127 - 1` (`kUnboundedMagnitude`, section 3).
A literal beyond it is malformed; a fold, coefficient or constant that would
leave it fails normalization with `NormalizationBudgetExhausted` ("an integer of
@Z leaves the magnitude 2^127 - 1 the core holds"), and the arithmetic
translation, which normalizes every term it reads, rejects with it. Every bound, when exceeded, rejects the evidence (`TRUST.md`
TCB-CORE-007): exhausting a resource is never success and never an assumption.
The compiler checks every obligation with the defaults. `kernel_limits_test`
checks each limit at its amount and one past it, and over generated derivations
that evidence accepted under a limit is accepted under every greater one.

The functions below `check` and `Context::define` recurse as deep as the
arguments are nested, so the thread that makes the call needs stack in
proportion to that nesting. `max_term_depth` bounds it for what the kernel
validates. It does not bound it for what a rejection describes: a proposition
that evidence states is written out before anything has validated it, and it is
copied and destroyed whatever its nesting.

The float folds (section 9) add no limit: every integer they form is proven
to stay below 2^128, for `fof_int` of any value the kernel holds
(`kadd_width`, `kmul_width`, `kdiv_width`, `norm_width` and `shift_wrap` in
`formal/rocq/FloatKernel.v`).

---

## 15. What the kernel does not contain

- **No axioms.** There is no axiom or assumption former and no way to admit a
  proposition without evidence. Trusted laws are premises closed over the goal
  (section 1); runtime validation sites, unsafe blocks, standard-library models
  and imported contracts are reported beside a claim and never enter the kernel
  as facts (`TRUST.md` 25–31).
- **No memory.** Places, versions, regions, capabilities, lifetimes and storage
  generations are correspondence-layer notions (`TRUST.md` 14, 15); none is a
  term or a proposition, and a capability has no path to the kernel's language.
- **No cyclic definitions.** The structural recursion operation in section 6
  emits acyclic rows. Recursive C++ functions and loops rely on separately
  checked descent obligations.
- **No solver and no search.** The kernel checks evidence; it never looks for
  it. The only procedures it runs are normalization, the arithmetic translation
  and certificate checking, each fully stated above.
- **No witness search or unguarded integer induction.** Existentials need
  explicit witnesses. The natural principle requires a guard on the exact
  integer binder. Collections use typed observations. A keyed observation is
  total and opaque. Normalization visits both operands without reducing the
  lookup itself. Bounds, key membership, finite support and extensional
  equality require separate propositions from the correspondence layer.
- **No classical principle.** Nothing grants `P || not P`.
- **No real numbers and no floating-point environment.** A float is a value of
  its format (section 3); no term denotes a real number, no rule reasons about
  the reals, and rounding is to nearest with ties to even only. There is no NaN
  payload, no exception flag and no rounding-mode state, and the kernel never
  uses the host's floating-point arithmetic (`TRUST.md` TCB-CORE-008).

---

## 16. Testing

The kernel's tests look for acceptance of something false, since a rejection
proves nothing about soundness (`TRUST.md` TCB-TEST-001).

- **Rejection tests.** `tests/kernel/check_test.cpp`,
  `adversarial_kernel_test.cpp`, `malformed_test.cpp`, `induction_test.cpp`,
  `existential_test.cpp`, `integer_domain_test.cpp`, `arithmetic_test.cpp`,
  `float_test.cpp`, `int_facts_test.cpp`,
  `definedness_test.cpp`, `paths_test.cpp`, `limits_test.cpp`,
  `value_model_test.cpp` and `evidence_regression_test.cpp` state, rule by rule,
  valid evidence that must be accepted and the nearest invalid evidence that
  must be rejected: wrong binders, wrong sides, forged hypotheses, capture,
  restatements that differ, malformed terms, overflowing certificates, a signed
  induction binder, and induction's premises pinned to exactly the ones the
  kernel must state, range premise included, a false witness and a witness
  escaping the scope that opens it, and at `@Z` a claim true of the integers
  refused at the machine type where it is false, a fold leaving the magnitude
  refused rather than wrapped, representability and `int(0, unsigned)` refused,
  and false claims with no small certificate the kernel takes.
- **An independent model.** `tests/support/kernel/kernel_model` gives every
  well-formed term a value and every proposition a truth value by evaluation,
  never by the kernel's own normalization, substitution or arithmetic. Machine
  integers are the machine's; `@Z` is the integers, computed exactly in 128 bits
  and unknown beyond them; each abstract or indexed type is a small carrier
  whose observations are seeded pseudo-random functions. Integer types up to 4
  bits are enumerated and wider ones, and `@Z`, sampled at their edges and at
  seeded values. Truth is three-valued: a quantifier it could not enumerate or an
  exhausted budget gives `Unknown`, never a guess, and `False` is reported only
  with a counterexample.
- **The oracle.** `tests/support/kernel/kernel_generator` builds derivations
  rule by rule, each premise derived or supposed, with deliberate defects (a
  wrong argument, a wrong side, a swapped case, a restatement that differs, a
  claimed conclusion the step does not give), and arithmetic and automation
  samples whose certificates the untrusted refutation search and automation
  propose. `kernel_oracle` checks that the verdict is deterministic, that an
  acceptance carries its goal, and that an accepted goal is not `False` in any
  interpretation of the model; for terms, that normalization keeps a term's
  type and value and is idempotent, and that substitution and shifting mean
  what evaluation in an environment means. The generator includes guarded
  natural induction under binders and substitution inside lookup keys.
  For generated proofs, the oracle can corrupt a premise, a fact row or
  a certificate on a selected path and require the kernel to reject it.
  On a proof failure, the oracle retains the original example and tries
  up to 64 smaller candidates. Each replacement must reproduce the failure
  on the whole proof under the original context and goal.
- **In-suite property runs.** `tests/kernel/model_oracle_test.cpp`,
  `substitution_property_test.cpp` and `proof_fuzz_test.cpp` run the generator
  from fixed seeds. The derivation run requires acceptance and rejection
  of damaged evidence for each of the nineteen rules. The structural run
  checks every proof constructor at the root of a candidate for a false goal.
  Per rule the oracle reports accepted derivations, rejected roots,
  damaged steps refused and the split between confirmed and inconclusive
  model results. A separate Boolean evaluator enumerates all assignments
  and checks the optimized evaluator's truth, exhaustion and remaining
  budget. The [performance history target](CI.md) records work counts for
  nested unused binders, near-exhaustion and dependent witnesses.
  The definition tests also enumerate introduction proofs over
  two Boolean variables and both literals, with malformed counterparts.
- **Fuzz targets.** `tests/fuzz/kernel_proof`, `kernel_arithmetic` and
  `kernel_terms` run the same oracle on derivations, arithmetic and terms
  decoded from bytes; `kernel_certificate` gives the certificate checker
  systems and certificates decoded directly from bytes and searches a box of
  integer points for one an accepted certificate should have excluded.
  `kernel_definitions` varies the recursive step, nested predicates and
  indexed records with signed or unsigned keys. It compares staged,
  direct and deferred family application, including an unused flag and
  substitutions with the wrong nominal type or integer key.
  The extracted checker independently replays the resulting rows and
  evidence in `formal_coq_definitions`. Every
  build replays each corpus, and CI's Fuzzing job searches under AddressSanitizer
  and UndefinedBehaviorSanitizer (`docs/CI.md`, "Fuzzing").
- **Mutation testing.** `scripts/test-mutations.sh` disables one check of the
  kernel at a time — each structural comparison of a derived conclusion with the
  goal, capture-safe shifting, hypothesis scope, the certificate check, each
  premise's evidence — in a disposable copy and requires a test to fail
  (`AGENTS.md` 24).

A finding in any of these is a soundness defect and follows `SECURITY.md`. The
absence of findings is evidence of care, not a proof: the model is finite, and
generated derivations cover what the generator can build.

---

## 17. Mechanization plan

The nineteen-rule core is mechanized in `formal/rocq`. The configured proof
assistant is Rocq 9.3.0 (Stdlib 9.2.0), replacing Coq 8.18.0
(`tools/formal/check.sh`, CTest `formal_kernel_model`, CI job *Formal model*).
Earlier audit records apply to their original toolchain; a clean Rocq audit
is required after the migration.
The model states `cppl-core-0.19.0` (`core_version` in `Syntax.v`), and
`tests/architecture/formal_model.sh` fails if the kernel's core version or its
number of term formers, primitives, float primitives, float lemma rows,
integer lemma rows or evidence formers differs from the model's,
so a core change cannot leave the model describing another core
(`TRUST.md` TCB-META-001). Every theorem below is audited by `Print Assumptions`
to rest on nothing but Coq's kernel: no axiom and no admitted proof
(TCB-META-003).

| Milestone | State | Where |
| --- | --- | --- |
| M1 syntax and semantics | done | `Syntax.v`, `Semantics.v`: types, terms, propositions, evidence; machine integers and `@Z`, every primitive, `wrap` in range and exact on representable values, `rem` in range; `Typing.v` (`z_exact`, `z_typing`); `Domains.v` (`@N` and the conversions between the machine integers and `@Z`); floats on `FloatRound.v`, `FloatOps.v` and `FloatEncode.v` |
| M2 term operations | done | `Semantics.v` (`eval_shift`, `eval_inst`, `holds_pshift`, `holds_pinst`), `Typing.v` (typing preserved by both), `Normalize.v` (`nf_sound`: normalization keeps the type and the meaning of every typed term; `nfprim_sound` for the float folds, which compute with `FloatKernel.v`) |
| M3 arithmetic | done | `Linear.v` (`lin_sound_model`: the translation of section 12), `Certificate.v` (`check_certificate_sound`: certificate checking, section 13) |
| M4 the rules | done, with no premise about normalization or arithmetic left | `Checker.v` (`check_sound`, `check_consistent`), `FloatFacts.v` (`float_row_sound`, rule 18, on `FloatOrder.v`), `IntFacts.v` (`int_row_sound`, rule 19), `Consistency.v`, `Normalize.v` (`check_sound_normalized`), `Linear.v` (`check_sound_closed`, `check_consistent_closed`, `kernel_sound`, `kernel_consistent`); `Derived.v` (the compositions proof statements and automation build, each accepted exactly when its parts are, and the well-founded order termination measures descend in) |
| M5 reference checker | implemented | `tools/formal/ExtractReplay.v` extracts the checker for differential tests and observed judgments |
| M6 re-checkable evidence | implemented | `EvidenceReplay.v` checks definitions and obligations in independently replayed units and builds |

`check_sound` is the soundness theorem of M4: if `check` accepts evidence `e`
for `P`, `P` holds in every interpretation and every environment. It takes the
two procedures the rules call as parameters, each with the one property the
proof needs of it, stated as a hypothesis: that normalization preserves the
meaning of a typed term (M2) and that an accepted arithmetic step's facts entail
its goal (M3). Everything else the rules do is defined in the model and proven:
typing and well-formedness, structural comparison, capture-safe substitution
and shifting, the hypothesis context and its scope, the premises the kernel
states for conditional elimination and for induction, and the goal staying well
formed wherever the checker reaches it. `syntactic_consistency` discharges both
premises for the checker whose reflexivity compares terms as written and which
has no arithmetic step, which is every rule but 1 and 9 exactly: no
evidence, well formed or not, establishes `False` in it, unconditionally.
`Normalize.v` discharges the M2 premise for the kernel's normalization and
`Linear.v` the M3 premise for its arithmetic, both below: `check_sound_closed`
is `check_sound` for the checker of every rule, with no premise about
either procedure left.

`OrderedModel.v` constructs an interpretation from ordered admission.
On adding a fresh definition, its meaning is evaluation of its body
under the previous interpretation. Every call in a typed body resolves
in that prefix. Extending the interpretation therefore preserves the
old equations and the new body's value. The construction uses fixed
well-typed observations to exhibit one model. Soundness still ranges
over every model. `ordered_consistency` and `ordered_replay_consistency`
exclude evidence of falsity for any list accepted from the empty
context, with no supplied interpretation. `native_ordered_consistency`
also covers the forward-order admission model.
`ordered_literal_equality` shows that accepted integer literal equality
requires equal values. `ordered_document_valid` gives one interpretation
for every result in a successful replay. It preserves premises on
relative results and the names of trusted assumptions.
`no_proven_false_entry` excludes a `PROVEN` result for `False` at
any position in that document.

`DerivedDefinitions.v` proves formation and meaning of substitution
through the full parameter list (`family_formation`, `family_meaning`)
and the semantic consequence of accepting the resulting instance
(`family_acceptance`). `admitted_iteration` derives the primitive
recursion equation for every rank whose successor rows are present in
the context. `parameter_values` proves that the generated variables
recover the parameters in declaration order. Given the signatures and
bodies for the step, base and successor rows, `expanded_equations`
proves that the last call equals direct iteration of the original
base and step bodies. `emit_rank` constructs the list in admission order.
`emitted_lookup` proves that every generated row is present with the
specified body. `emitted_iteration` derives iteration from successful
admission of that list after an arbitrary prefix. `apply_then_member`
proves that retaining self for a second substitution gives the same
predicate as applying the full argument list. `AuditOrderedModel.v`
checks the assumptions of these results. The correspondence of the C++
expansion to those rows and arguments remains a separate implementation
obligation.

`Exists(T, P)` (`PEx` in `Syntax.v`) holds when some value of the domain
`Forall(T, P)` ranges over satisfies `P`. Its two rules are in `chk` as
`check_under` states them. `exists_intro(T, t, P, e)` requires `Exists(T, P)`
well formed and structurally equal to the goal and `t` of type exactly `T`,
and checks `e` against `P[t]`. `exists_elim(Exists(T, P), e1, e2)` requires the
existential well formed, checks `e1` against it and `e2` against
`Forall(T, P -> shift(Q, 1, 0))`, which the checker states from the goal `Q`.
The cases of `chk_sound` for them take the witness's value as the value
`Exists` asks for, and apply the premise of elimination to whichever value
`e1` provides, which the shifted goal cannot name. Every theorem below covers
them with no new premise.

The mathematical integers `@Z` are the integer type of width 0, signed
(`TInt 0 true`, `z_ty` in `Syntax.v`); width 0 unsigned is no type. Their
domain is every integer, and the type-level modulus, range and wrap
(`tmod`, `tin_range`, `twrap` in `Semantics.v`) are 0, every integer and the
identity at width 0 and the machine ones at every other width, so each
primitive of section 4 is the exact operation at `@Z`: the ring operations,
truncating quotient and remainder with their total definition at a zero
divisor, and a conversion into `@Z`, while a conversion out of it wraps.
`z_exact` states that, and `z_typing` that `@Z` is a type, width 0 unsigned is
not, and `add_fits`, `sub_fits` and `mul_fits` are ill typed at `@Z`, since
representability is asked of a machine type only. Induction at `@Z` is the
guarded form of rule 15 (section 11): `strip_nat_guard` recovers the motive, and
the model proves that the recovered motive with its guard restored is the goal and
that the goal holds at a negative value. Every theorem below covers `@Z` with no new premise; the
machine-only functions `Bits.v` reasons with are unchanged, and `prims_agree`
states its agreement at the widths C++ shifts and bitwise operators have, 1
and above.

Floats (RFC 0030) are `TFloat F` in `Syntax.v`, with `FLit` and `FPrim` as
terms and `EFloat` as rule 18's evidence. A value of `float(F)` is
`FloatOps.v`'s value of the format, so every primitive is the model's
operation, and a literal's value is `FloatEncode.v`'s decoding, which is one
to one on canonical encodings (`decode_valid`, `encode_decode`,
`encode_canonical`, `decode_encode`). The kernel's folds compute on encodings
with integers below 2^128 (`FloatCell.v`, `FloatKernel.v`), and each primitive
so computed is proven equal to the model's (`kadd_correct`, `ksub_correct`,
`kmul_correct`, `kdiv_correct`, `kof_int_correct`, `kconvert_correct`,
`kneg_correct`, `kcompare_correct`, `classify_correct`, `ktrunc_correct`);
`nfprim_sound` rests on them. `float_row_sound` proves each row of rule 18
from the theorem of `FloatOps.v` or `FloatOrder.v` it transcribes, and
`float_row_beyond` that no `k` of 59 or more has a row. Every theorem below covers
floats with no new premise.

The integer lemma table (RFC 0033) is `EInt` in `Checker.v`, rule 19's
evidence. `IntFacts.v` proves each row from `Z.quot`'s properties in Coq's
standard library: `quot_in_range` (the quotient stays in range unless it is
the least value over -1), `mul_quot_in_range` (its product with the divisor
does), `quot_antitone_nonneg`, `quot_antitone_nonpos`, `quot_rem_wrap`,
`rem_self_value` and `quot_self_value` (a value over itself, with
`one_in_range` for the types that have a 1). `int_row_sound`
proves every row and `int_row_beyond` that no `k` of 12 or more has one.

`Domains.v` states `@N` and the conversions between the machine integers and
`@Z` as the obligations generator lowers them, and proves what each statement
means. `@N` is no type of the core: it is `@Z` at its nonnegative values.
`nat_member_sound` shows that the membership the generator states of a value of
`@N`, the predicate of `0 <= n` at `@Z`, means `0 <= n` and is well formed of a
term of `@Z`. `nat_quantifiers` shows that a universal over `@N`, lowered to
one over `@Z` that supposes the membership, and an existential, lowered to one
that states it, range over the naturals. `nat_closed` shows that `+`, `*`, `/`
and `%` of naturals are natural, including the total quotient and remainder at
a zero divisor, so none of them owes anything. `nat_sub_defined` shows that the
obligation of `a - b` at `@N`, `b <= a`, holds exactly where the difference is
natural, and `nat_of_defined` that the obligation of `@N(x)`, `0 <= x` at the
type of `x`, holds exactly where the converted value is natural, and always at
an unsigned machine type. `z_embedding` shows that `@Z(x)` of a machine
integer is of `@Z` and has `x`'s value, and that converting it back into
`x`'s type gives `x`. `z_narrow` shows that a value of `@Z` converted into a
machine type and back is the same value exactly where it lies in the type's
range, the two comparisons with its least and greatest values: the range proof
a conversion out of `@Z` needs. `z_no_induction` shows that the checker
refuses `unsigned_induction` at `@Z` whenever `strip_nat_guard` fails. These are
facts about the model's semantics and checker. That
`compiler/obligations` states what `Domains.v` names (`membership` in
`contracts_membership.cpp`, `Definedness::Natural` in `definedness.cpp`) rests on
reading, as for `Bits.v`.

The modules `MachineDefined.v`, `RefinementCore.v`, `TerminationCore.v`,
`ErasureCore.v`, `TrustClosure.v` and `Core*.v` state principles the layers above
the kernel rely on: guarded machine operations, finite collections with
extensional equality, dependent refinement families, well-founded lexicographic
descent, override substitutability, object generations, erasure of proof
arguments, the order of the proof gate and erasure, and the propagation of trust.
Each is a theorem about the model it defines. None states that the C++ code that
builds obligations, erases text or reports trust computes that model, and nothing
the kernel checks rests on them. `Audit.v` prints their assumptions as well.

The modules `Resource*.v` state the resource calculus (`SPEC.md` 32.7) and
transcribe its checker, with the soundness of what the transcription accepts
(`TRUST.md` TCB-RES-005). The resource checker is not part of the kernel, and
nothing the kernel checks rests on these modules.

The `Compilation*.v` modules check one compilation unit as Rocq data. From the
observations a compile records (`tools/formal/REFINEMENT.md`) they decode the
resolved declarations, the VIR and the published claims, and `validate` accepts a
unit only when every function, contract and Law of it lies in a scalar fragment
they admit and every obligation is the one the model generates. For an accepted
unit, the claims hold in the model's semantics of that fragment
(`certified_all_claims`, `certified_contract_semantics`, `every_contract_covered`,
`every_law_covered`). An unsupported construct refuses the unit. This certifies a
unit against the model; it does not show that the C++ compiler or the machine code
implements the model's semantics, which is section 17.1's subject for the kernel
and is not formalized for the rest.

`Derived.v` states the compositions of rules that proof statements elaborate
to (`compiler/obligations/src/generate_proofs.cpp`, `generate_cases.cpp` and
`generate_evidence.cpp`) as the rules they are used as. A proof statement adds no rule: the kernel checks its composition rule by
rule, and `check_sound` covers it already. What these theorems add is that the
composition is accepted exactly when its parts are, so the statement is
neither weaker nor stronger than its specification says. Proof `let`
(RFC 0024) elaborates to `implies_elim(P -> Q, implies_intro(P, rest), e)`,
closed over the goal's quantifiers. `chk_let` shows that the checker accepts
it exactly when `P` and the goal `Q` are well formed, `e` proves `P` in the
context standing at the `let`, without `h`, and `rest` proves `Q` with `P`
added as the newest hypothesis (`SPEC.md` PROOF-012 to PROOF-015).
`chk_quantify` shows that evidence closed over a goal's quantifiers is checked
underneath them, and `chk_let_quantified` restates `chk_let` there.
`check_let` and `kernel_let` show that at the top a `let` is accepted exactly
when `e` proves `P` and `implies_intro(P, rest)` proves `P -> Q`, and
`let_sound` and `kernel_let_sound` that the rule is sound read on its own.
`assume` and `rewrite` are one rule each under the goal's quantifiers:
`chk_assume` shows that the rest is checked with exactly the premise the goal
supposes added, and `chk_rewrite` that it is checked against the motive at the
equality's right side. One split of `cases` is conditional elimination at a
boolean discriminator whose two arms are both 1, under the goal shifted past
the hole; `chk_split` shows that it is accepted exactly when the discriminator
is a boolean, the goal is well formed and each case proves the goal with the
discriminator's truth, or its falsity, supposed, and `split_sound` that it is
sound. The last case of a split, where every discriminator is false, is a `let`
of their conjunction. A contradiction, and an omitted case, is falsity
elimination from linear arithmetic refuting the named evidence and the
premises standing there: `chk_contradiction` and `contradiction_goal_free`
show that the goal takes no part, so the same evidence closes every goal or
none, and `contradiction_sound` that what it is accepted for is that the
context cannot occur. Induction with written arms is unsigned induction whose
step introduces the binder, the range premise and the hypothesis in that
order: `chk_induction` shows that it is accepted exactly when the zero arm
proves the base and the successor arm proves the successor's case with those
two supposed, and `induction_sound` that it is sound. `apply` eliminates the
evidence for a chain of premises at each in turn, outermost first:
`chk_apply` shows that it is accepted exactly when the chain is well formed,
its evidence proves it and each premise's evidence proves that premise.
Instantiating a proof eliminates its quantifiers at each argument in turn:
`chk_instantiate` shows that, where every definition has a supported result
type, it is accepted exactly when the quantified proposition is well formed,
its evidence proves it and each argument has the type its quantifier binds.
Evidence for one equality offered for another whose sides have the same
normal forms is two equality eliminations at reflexivity, the right side
first: `chk_convert` shows that, where every definition has a supported result
type, it is accepted exactly when both equalities are well formed, the sides
share their normal forms and the evidence proves the equality it offers, and
`convert_sound` that it is sound.

Automation composes the same rules. Rewriting with an available equality in
the opposite direction uses symmetry, an equality elimination at reflexivity,
which `chk_symmetry` shows is accepted exactly when the evidence for the
equality is. A total contract's theorem is the postcondition at the body's
value rewritten to the call at reflexivity: `chk_linkage` shows that it is
accepted exactly when the call and the value share a normal form and the
postcondition holds of the value. Definitional evidence introduces the goal,
chooses a side of each disjunction and closes each equality by reflexivity:
`chk_definitional` shows that it is accepted, in any context, exactly when
every equality it reaches is definitional. Case analysis on a boolean is
conditional elimination between one and zero, and `chk_cases_on` shows that it
is accepted exactly when each case is, as `chk_split` shows of `cases`.
Rewriting builds its own motive: `rewrite_context` restates the goal beneath
the hole and takes every occurrence of the side rewritten out of it, as
`make_rewrite_context` does, and `rewrite_context_inst` shows that the goal is
the motive's instance at that side. So `chk_rewrite_context` shows that the
rewrite is accepted exactly when the equality's evidence, the motive and the
rest at the other side are, and `chk_rewrite_context_back` the same where the
right side is the one found, rewritten from the equality turned around.
Splitting on a selection a premise states something about is conditional
elimination under the motive `stated -> goal`, the goal shifted past the hole,
then implication elimination at the premise: `chk_premise_split` shows that it
is accepted exactly when the premise and the goal are well formed, the
selection is typed, each case proves the goal with the condition's outcome and
the premise at that case's value supposed, and the premise's evidence proves
it.

A proof resting on trusted laws is closed over their statements, the first
outermost: `chk_relative` shows that it is accepted exactly when its evidence
proves the claim with the laws supposed, the last the newest hypothesis. A
proof so closed is used by another resting on the same laws by discharging
each law at the hypothesis supposing it, outermost first: `chk_discharge`
shows that this is accepted exactly when the closed proof is and each
hypothesis states its law. An omitted case is its refutation closed over the
path's binders and premises, outermost first, and then over the trusted laws:
`chk_intros` shows that introductions are checked beneath them, and
`chk_omitted_case` and `omitted_case_goal_free` that the case is accepted
exactly when the refutation is, beneath both, whatever the goal.

Termination measures are not composed: each descent a loop iteration or a
recursive call owes is an obligation the kernel checks on its own. What the
descents rest on is that the lexicographic order of unsigned components they
state is well founded. `holds_plex` shows that the descent obligation
`lexicographically_below` states means that order of the measures' values,
`unsigned_nonneg` that a value of a supported unsigned type is nonnegative,
and `descent_wf` and `no_infinite_descent` that the order is well founded, so
no sequence of states descends forever. `descent_of_obligation` shows that a
descent the kernel proved, read where each component of the next measure is a
value of its unsigned type, is a step of that order. A recursion group is
established once every member's conditions and descents are proven:
`calls_wf`, `group_induction` and `group_terminates` show, for any relation of
calls within the group each of which descends, that a contract holding of an
invocation whenever it holds of every call the invocation makes holds of every
invocation, and that no chain of calls goes on forever. Applying them to a
program needs what the model does not have: an execution semantics of VIR
giving the calls a member's body makes at its arguments and what it is for a
contract to hold of an invocation, and a proof that the condition obligations
the generator states, once proven, are the induction's step. That rests on
reading.

That the generator and automation build these compositions and state these
descents rests on reading; `kernel_derived_rules_test` checks the same
equations of the C++ kernel over the derivations of section 16, each put as a
`let`'s evidence and as its rest, as a split's cases, beside a premise
refuting it, instantiated at an argument of its binder's type and of another,
converted to an equality with a side of the same normal form and of another,
reversed, split on a boolean between one and zero, supposed beside a premise
split on its selection, closed over trusted laws and discharged at them, and
refuted beneath an omitted case's introductions; `unit_automation_compositions_test`
puts goals to the producers that build them and rewrites generated facts
through the motives `rewrite_context` builds.

`Normalize.v` models the normalization of section 9 (`normalize_impl` in
`kernel/src/context.cpp`, `normalize_primitive` and the polynomial reader in
`kernel/src/arithmetic.cpp`): definitions unfolded into their bodies, operands
normalized, arithmetic of one type read into a polynomial modulo `2^w` over its
opaque subterms (modulo 0 at `@Z`, where its coefficients are exact) and
rendered back, and comparisons, negation, selection, representability,
division and conversion folded where the kernel folds them; at `@Z`, which has
no bounds, a comparison is folded only between literals and between identical
operands.
`nf_sound` proves that it keeps the type and the meaning of every typed term,
and `check_sound_normalized` is `check_sound` with reflexivity deciding equality
by it, so the M2 premise is discharged. Its remaining conditions are on the
interpretation, not the checker: it gives each admitted definition the meaning
of its body, as it already gives each observation and call a value of its type.
Termination is by construction: unfolding is bounded by fuel, where the kernel
bounds it by the limits of section 14. One table of terms,
`tests/kernel/normalization_edges.tsv`, ties the model's computation to the
kernel's: every primitive at widths 1 to 64, signed and unsigned, at the edges
of its type (wrapping at the maximum and minimum, the least signed value over
-1, division and remainder by zero, conversion between every two of the types), the
folds that hold for every value of a variable (`x - x`, `x * 0`, `x + x` at
width 1, comparisons against the bounds, equal selection arms, `x / 1`, `x % 0`),
and every primitive typed at `@Z` past the machine widths' edges, up to the magnitude
`2^127 - 1` the core holds, with conversions into it and out of it.
`kernel_normalization_edges_test` normalizes each with the kernel, and
`tools/formal/check.sh` states each as an `Example` of the model's normalizer
proven by computation, so either side disagreeing with a row fails. The model's term order does not compare
the domains of observations and elements, so its normal forms can differ in
placement from the kernel's; that bears on which reflexivity steps the two
accept, not on soundness, since placement never changes a value.

`Linear.v` models the translation of section 12 (`arithmetic_system` and its
`Builder` in `linear_builder.hpp`) step for step: `value`, `variable`,
`define_conversion`, `define_division` and `truth` as one recursion, `fact`,
`refuted` and `arithmetic_system` over them, and rule 9's check, `lin_ok`, as
the system it builds refuted by the certificate checker of `Certificate.v`. The
loop over monomials and the constraints of a division (`each_var`,
`same_sign`, `known_divisor`, `unknown_divisor`) are lifted out of the
recursion as functions that compute what the kernel computes. Variables and
constraints are made in the kernel's order, and one normal term at one type
gets one variable, so a certificate naming the kernel's positions and
variables names the model's. `NativeConfiguredCheck.resume_build_exact`
proves that resuming at any fact boundary in the configured model gives
the same ordered system or refusal for any remaining facts and goal.
`lin_sound_model` proves for this translation
what `Checker.v` supposes as `lin_sound`: if `lin_ok` accepts, every fact and
the goal are well formed, the environment is well typed and every fact holds,
then the goal holds. A valuation making the facts true and the goal false gives
an integer assignment, in which a value variable takes its term's machine value
and a wrap variable the multiple of `2^w` its term wrapped by, that satisfies
every constraint and disjunction of the system (`translation_sound`, by
induction on fuel over the five functions); `check_certificate_sound` says an
accepted certificate leaves the system no integer solution, so no such
valuation exists. `check_sound_closed` is `check_sound` with reflexivity
deciding by the model's normalizer and linear arithmetic by this translation
and the certificate checker, and `check_consistent_closed` is its corollary
that no evidence establishes `False`. `kernel_sound` and `kernel_consistent`
state the two with the acceptance of the evidence as the only premise: they
quantify over every `context`, the definitions with the conditions on which
section 6 admits them, and every `model` of it, an interpretation with the
conditions below. What they leave are conditions on the
interpretation and on the definitions, not on the checker: the interpretation
gives each observation, element and call a value of its type and each admitted
definition the meaning of its body (`proj_ok`, `elem_ok`, `call_ok`,
`call_body`), and each definition has a supported result type and a body of
that type (`sig_ok`, `body_typed`), two of the conditions on which section 6
admits it. A coefficient list in the model may repeat a variable or hold a zero
coefficient where the kernel's map would not; the constraint means the same.
Where the two normal forms differ in placement, the sharing of variables can
differ too, which bears on which certificates the two accept, not on
soundness. At `@Z` the translation is exact, as the kernel's is: a value
variable is not bounded, a sum is its monomials' variables with exact
coefficients and no wrap variable, a conversion into `@Z` equals its operand
and records the source's range where the source is a machine type, a
conversion out of it is the wrap-variable path of any narrowing, a static range
over a value of `@Z` exists only where such a range was recorded, and a
division by a literal states the signed constraints.

A second table, `tests/kernel/translation_edges.tsv`, ties the model's
translation to the kernel's as the first ties normalization: 97 steps, each its
binders' types, its facts and its goal, with the system the translation builds
from them, its number of variables and every constraint and disjunction in the
kernel's order, which is what a certificate's positions name. The rows cover
every path of the translation: a constant, a single variable and a wrapped sum
at every width from 1 to 64, signed and unsigned, at the edges of each type;
every comparison held and refuted, with the literal on either side, under
negation and as an equality of two conditions; representability exact,
decided by the operands' ranges either way, and left to its value; widening,
narrowing and sign-changing conversion; division and remainder by a literal of
either sign, by one of the folded divisors, by an unknown divisor, signed and
unsigned, and sharing one division; a goal of `False`, of a condition and of
an equality; each of those paths at `@Z`; and the obligation of `a - b` at
`@N`, that of `@N(x)` at a signed type, and a value taken through `@Z` and back
in both directions. `kernel_translation_edges_test`
translates each with the kernel,
and `tools/formal/check.sh` states each as an `Example` of the model's
`arithmetic_system` proven by computation, comparing each constraint as the
kernel keeps it, its variables merged, in increasing order and with nonzero
coefficients; either side disagreeing with a row fails.

A third, `tests/kernel/check_edges.tsv`, ties the model's checker to the
kernel's: propositions, each with evidence and whether the checker accepts
it. Every rule has an acceptance and its near misses: a binder, hypothesis,
side, restatement, motive, premise, witness or certificate that is wrong in
exactly one place, a hypothesis out of scope or shifted wrongly under a binder
or across the premise an existential elimination opens, reflexivity across a
fold and against one, induction over a signed type or another width, linear
arithmetic over a fact or goal it does not admit, Farkas sums, integer splits
and disjunction cases that do and do not refute, goals that are ill typed,
open or at an unsupported width, reflexivity, induction, linear arithmetic
and existentials at `@Z`, and `@N`'s obligations discharged and not, with an
existential over `@N` witnessed by a natural and by a negative integer, and
proof `let`'s composition accepted at the top and under a binder and a
premise, refused where its evidence does not prove what it states or names
`h`, and where its rest names another premise in `h`'s place; a split of
`cases` accepted, and refused with its cases' bodies traded and with the goal
not shifted past the hole; a contradiction closing an equality and `False`
alike, and refused where the premises can hold; and an application and an
instantiation of two steps each, refused with the premises' evidence and with
the arguments traded; a conversion, refused where a side's normal form
differs and where the kept side is not shifted past the hole; symmetry,
refused with the kept side unshifted; definitional evidence, refused where
the side of a disjunction it chooses is not definitional; automation's
case analysis on a boolean, refused with its cases traded; and induction over
a guarded natural, also under a further binder and after a premise, refused
where the guard is absent, names another variable, is inside a premise, a
conjunction or an existential, or is stated at a signed machine integer, and
where the step does not suppose it; an instance that a capture would change;
each rule offered for the connective of another; a motive that leaves its hole
unused; a literal, an operand and a part of a proposition of the wrong type or
out of range; and a certificate of no weight, scaled, or naming a constraint the
system lacks.
`kernel_check_edges_test` checks each with
the kernel, and `tools/formal/check.sh` states each verdict as an `Example` of
the model's `check`, with its normalizer and its translation, proven by
computation.

A fourth, `tests/kernel/float_edges.tsv`, ties the float evaluation of
section 9 to the IEEE 754 model: operations on encodings, with the vectors
of `formal/rocq/FloatExamples.v` among them and every operation and comparison on
every two of the special values, as a processor that follows IEEE 754 computes
them. It has a row for every float
primitive and for the canonicity of a literal: the ties of rounding, overflow
at exactly half a spacing past the largest value, subnormal results and the
signs they keep, the infinities, NaN and the signed zeros as operands,
comparisons of NaN and of the zeros, conversions narrowing and widening,
integers rounded into each format from machine types and `@Z`, truncation
wrapped into its type, and literals that are not canonical, in both formats.
`kernel_float_edges_test` normalizes each with the kernel, and
`tools/formal/check.sh` states each as an `Example` proven by computation that
`FloatOps.v`'s operation on the decoded operands encodes to the row's result,
that `FloatKernel.v`'s evaluation gives it, and that the row's term has the
type the kernel test requires and normalizes to exactly that literal. A
canonical row states `canonicalb` and whether the literal is well typed.

The model omits the resource limits of section 14. They only reject, so the
model accepts at least what the kernel accepts, and a bound on what it accepts
bounds the kernel's. Its recursion is bounded by fuel instead: the
translation's by `max_linear_depth`, 4096 levels, where it descends three for
each level of a term and the kernel bounds a term's depth by `max_term_depth`.
Its arithmetic, in the translation and in certificate checking, is unbounded
where the kernel's is 128-bit and rejects on overflow, with the same effect, and
so is `@Z`, whose literals and folds the kernel refuses beyond the magnitude
`2^127 - 1`. The two table rows that pin such a refusal, one step of the
translation and one verdict, are not stated of the model; `tools/formal/check.sh`
names them in the files it generates and counts them in its last line.

What the model does not establish is that the C++ kernel implements it. The
model's checker is transcribed rule by rule from `check_under`, with the C++
function each definition restates named beside it, and its normalizer and its
translation are transcribed the same way from `kernel/src/context.cpp`,
`kernel/src/arithmetic.cpp`, `linear_builder.hpp` and `kernel/src/linear.cpp`. The drift test
catches a changed set of formers, not a changed rule, and the three tables
check normalization, translation and the rules on their rows only. The C++ kernel
therefore stays in the logical TCB (TCB-META-002). Running an extracted
checker on the same samples tests correspondence on those inputs only.

`Bits.v` is not about the kernel. It proves, over the integers and the model's
`wrap`, the identities by which the obligation generator
(`compiler/obligations/src/bits.cpp`) states C++ shifts and bitwise operators
with the primitives of section 4: a shift as the product with, or the
truncating quotient by, the literal `wrap(2^k)` wherever the shift's
obligations hold, at a constant count and at an unknown one, whose balanced
selection among those literals picks the count's own; `x & m` for a constant mask as the sum over the mask's runs
of `x mod 2^hi - x mod 2^lo`; `x & y` as the sum of `2^i` times the product of
the two bits `i`; `x | y` and `x ^ y` as `x + y - (x & y)` and
`x + y - 2(x & y)`; `x ^ ~0` as the greatest value less `x`; and a signed
operand reinterpreted as `w` bits and read back. `prims_agree` shows the
primitives it states them with are the model's. These are correspondence
lemmas: they model the identities, not the C++ that builds terms from them,
and nothing the kernel checks rests on them. `Audit.v` prints their
assumptions after the kernel's.

The milestones as planned:

**M1 — Syntax and semantics.** Types, terms, propositions and evidence of
sections 2, 4, 7 and 10 as inductive types; the machine semantics of sections 3
and 4 as functions on the integers; the model of the kernel's
`tests/support/kernel/kernel_model` generalized to every interpretation of the
abstract sorts: `⟦t⟧ρ` for terms and `⟦P⟧ρ` for propositions. Exit: the model's
machine operations proven equal to their definitions for every width 1..64.

**M2 — Term operations.** The substitution and shifting lemmas of section 8
(`⟦t[a]⟧ρ = ⟦t⟧(ρ, ⟦a⟧ρ)`, shifting as weakening) and meaning preservation and
termination of normalization (`⟦nf(t)⟧ρ = ⟦t⟧ρ`, section 9), including the ring
normal form modulo `2^w`, the canonical comparisons and every fold. Exit: the
reflexivity rule proven sound.

**M3 — Arithmetic.** Soundness of the translation of section 12 (a machine
valuation making the facts true and the goal false extends to an integer
solution of the system) and of the certificate checker of section 13 (an
accepted certificate leaves no integer solution). Exit: rule 9 proven sound.

**M4 — The rules.** The soundness theorem for the whole judgment: if
`check(Σ, P, e)` accepts, then `⟦P⟧ρ` holds in every interpretation and every
environment. Rule 15 needs finiteness of the unsigned type; rules 2, 4, 7, 8,
16 and 17 need M2; rule 9 needs M3. Exit: consistency relative to the calculus —
`False` has no closed evidence.

**M5 — An executable reference checker.** The public entry points in
`ReplayExecution.v` admit the definition context, then use the shared
bounded normalizer, checker frames, arithmetic builder and certificate
runner. A successful check implies acceptance by the logical checker at
the stated fuel. A refusal alone cannot establish what native code does.
`ReplayLimits.v` checks the products and running sums of each
Farkas combination in input order. `bounded_certificate_checked` and
`replay_linear_checked` show that passing those checks still requires
acceptance by the model. The executable also enforces the magnitude bound
on literals and polynomial coefficients at `@Z` (TCB-META-003). The underlying
mathematical model retains its unbounded integers. The goal is differential
agreement on the generator, fuzz corpora and every obligation the suite
produces. See [the comparison tests](CI.md#reference-checker-tests).

**M6 — Re-checkable evidence.** `EvidenceReplay.v` accepts a translated
document of the current kernel and core versions. Each definition must type
check against its predecessors. The final environment is checked again for
the signature and body conditions of the soundness theorem. For an obligation
with premises, `replay_relative_sound` establishes the implication over those
premises. `replay_proven_sound` establishes the goal for a closed proof under
the same interpretation conditions as M4. An explicit assumption must have
a nonempty subject, no premises and no proof. Both replay paths check the
identity `P -> P` to validate the closed statement. Only the identity has
been proved. The entry for `P` stays `TRUSTED` (TRUSTED-005). The inventory
binds its subject separately from its ID. `tools/formal/ReplayAudit.v` audits
these theorems separately. Rechecking all obligations of a build also
requires evidence from every translation unit and a way to establish its
completeness and origin (TCB-RECHECK-004).

**Erasure in a build replay.** For ERASE-005, ERASE-010 and ERASE-017,
`ErasureUnit.v` reconstructs each replacement from the recorded source
intervals. `ErasureCorrespondence.v` relates both byte streams by consecutive
regions and replacements. `checked_locations` covers every byte outside a
replacement even when earlier replacements changed length. It preserves
physical lines and the columns of non-whitespace bytes. `directives_exact`
requires each intersected directive on its own relative line, through its LF.
`ErasurePreservation.v` proves that changing non-LF proof bytes at fixed
layout and plan leaves accepted outputs identical. A recorded validation
states where the alias it resolves to is declared, since two scopes may each
declare one of the same name. `validation_preserved` proves that exactly one
recorded construct stands at that place, an unindexed alias of the name the
validation writes. The callee and the helper containing that alias's
predicate are present in the same output.

`ErasureReplay.v` relates successful compiler observations and scalar
certifications to the byte projection, the recomputed report and the paired
ABI checks. In both paths, `CompilationErasure.classified_at` assigns each
masked byte a nonempty role recognized by `ErasureGrammar.v`. An inline body
requires an adjacent Law header. The scanner checks boundaries and nesting
while leaving C++ expressions inside balanced groups opaque. It reads C++
literals as C++ does: a bracket or a quote inside a string, a character or
a raw string opens nothing, and a digit separator ends no number. A claim
cites its evidence by a name or a qualified name (GRAMMAR 5). By
`modifier_before_scope`, no checked plan erases a specifier word that `::`
follows, past white space and directive lines: that word begins a C++
qualified name (WORD-014). `ErasureSpellings.v` keeps accepted and refused
spellings as computed examples. Build replay
also reconstructs replacements and accounts for the bytes between field
tokens, including the delimiters of refinement declarations.

**Whole-program erasure (ERASE-005).** `ErasureSource.v` reads a separate
observation of contextual syntax, frozen before projection. It distinguishes
proof annotations from runtime declarations. A claim includes its semicolon.
A validation names the alias it resolves to and the place of that alias's
declaration, which records whether it has runtime users. `matching_source`
checks the same preprocessed bytes, ordered directives, coverage of nonempty
proof regions in both directions and a one-to-one ordered correspondence of
runtime declarations to recipes. Zero-length contract spans cover no byte.

The observation starts from the unit as written. It records the
preprocessed unit before math mode and each mathematical declaration it
replaced, with the fragment put in its place, and `read_program` makes
the replacements itself (`substitute`). `mathematics` requires each replaced
region to be one whole declaration (`ErasureGrammar.mathematical`, the
productions of GRAMMAR 3.1) at a word boundary with no directive line,
and each fragment to be erased by the checked plan: its bytes that are
not spaces lie in proof spans, no proof span crosses its boundary and no
inline body follows it. `substitute_collapse` proves that the program and the
written unit agree outside those regions once each region is reduced to
its line breaks. `written_unit_erasure` combines this with the checked
plan, so the certified runtime unit is the written unit with every
specification construct and every mathematical declaration removed. The
record has version 3. An observation of the program after math mode alone
(version 1), or one that names a validation's alias without its place
(version 2), is refused.

`ErasureLayout.v` reads ordinary regions and syntax nodes in order without
consulting the eraser's mask. `syntax_layout` proves by induction that this
reading agrees with masking the full input when nodes are ordered and
disjoint (`ordered_syntax`). Successful source decoding establishes that
condition. In `ErasureSemantics.v`, `source_input` consumes the resulting
regions and interprets each runtime declaration at its site.
`interpret_splice` proves agreement with splicing in the replacements,
including after changes in length. `language_erasure` combines these results
for every byte consumer. `runtime_erasure` lifts the equality to every
ordinary C++ observation of an ordered program with ordered syntax,
independently of capture or transport limits.

The extracted `ErasureSource.check_program` also checks the actual unit
record. `declaration_input` relates each reconstructed lowering to the
source meaning, including the condition for emitting a validator.
`erasure_correct` derives equality of the mathematical erasure and the
observed runtime file. `observable_erasure` transfers both directions of
the observation relation to the named units that passed replay. Ordinary
C++ semantics can examine the entire list before producing any result.
[TRUST.md](TRUST.md) describes the source and native toolchain boundaries.

**Execution after erasure (ERASE-005).** `ErasedExecution.v` takes the scalar
certificate and a second observation of the emitted program. Success of
`certify_erasure` implies the same scalar certificate counts and acceptance
of the pair (`certify_erasure_exact`). The path, input and output bytes,
proof and directive spans and reconstructed lowerings agree exactly
(`bound_projection_exact`). Both observations must agree on the target
and the recorded exported ABI. The runtime function inventory must match
the VIR by resolved symbol, including pure helpers without contracts.

`module_execution` and `executed_erasure` prove equality of the scalar
evaluators on the analysis AST, VIR and erased AST for every argument list,
including refusal. Each AST supplies its own table of validated callees.
`erased_contract` transfers the certified postcondition to an actual result
of the erased evaluator under the same model, argument validity and
precondition as the original contract theorem. These results concern the
recorded scalar programs. Contextual recognition, correspondence of the
two ASTs to C++ and native execution retain the boundaries described in
[TRUST.md](TRUST.md).

### 17.1. Native execution refinement (M7)

M7 extends the mechanized core with models of the production kernel's
execution. Its target is an implication from an actual successful native
execution to acceptance by the existing mathematical checker, followed by
its soundness theorem. It does not add another production checker or replace
the M5/M6 replay architecture. The following modules are in `formal/rocq/`;
their new proof scripts and source certificates are subject to the closure
conditions in [STATUS.md](STATUS.md#native-kernel-refinement-m7).

#### Source-bound native kernel verification

The refinement is stated about the kernel's C++ source as it is in the
repository, not about a separately written model of it. The chain has six
links; each is listed with what checks it.

1. **Captured text.** `tools/formal/capture_native_sources.sh program` writes
   every file of the inventory, whole and byte for byte, into the generated
   module `NativeKernelText.v` (`kernel_sources`); `tools/formal/check.sh`
   regenerates it on every run. Independently, `native_octets.sh` reads each
   path and file as hexadecimal bytes. A leading 1 on each packed word
   preserves leading zero bytes. `NativeKernelSourceBytes.source_bytes_exact`
   proves in Rocq that decoding those words and splitting on LF yields
   exactly the ordered paths and lines consumed by the parser. The other
   capture modes write line slices of
   the same files into the source-fragment inputs (`Native*Input.v.in`) used by
   the earlier fragment proofs.
2. **Pinned identity.** `tools/formal/native-source.blobs` lists the kernel
   files with their Git blob object IDs, which this repository computes with
   SHA-1 (`git hash-object`); twelve rows also carry a SHA-256 digest of the
   file contents. `tools/formal/verify_native_source.sh` refuses any file whose
   identity differs and recaptures after the run to detect drift. The pin
   detects change to the reviewed text; it is evidence of identity, not of
   meaning, and it is no stronger than those hash functions.
3. **Formal execution.** `NativeCxxLexer.v` and `NativeCxxParser.v` read the
   captured text. Headers containing an unnamed namespace are expanded at
   their unique include site so internal names belong to the including
   translation unit. `source-is-parsed` proves that parsing consumes all of
   `kernel_sources` and overload resolution produces exactly the interpreted
   program (`NativeKernelParsing.v`). `entry-point` identifies `check` in
   `kernel/src/check.cpp`. Starting at the independent byte input,
   `dispatch_exact` rebuilds names, tables, layouts, globals, functions
   and the entry index. `byte_call_exact` proves equality of interpreter
   calls at every depth. `NativeCxxSemantics.v` and the other `NativeCxx*.v`
   modules give that program an execution: values, a heap with lifetimes,
   frames, integer arithmetic, exceptions, and the outcomes `Returned`,
   `Raised`, `Undefined` and `Terminated`, run to a given interpreter depth.
4. **Refinement statement.** `tools/formal/audit/NativeObligations.v` states,
   for every admitted call (`callable`), that the run ends well
   (`native_kernel_refinement`): an acceptance publishes exactly the goal given
   and the mathematical checker accepts it; the caller's goal and evidence are
   unchanged. A storage exception must preserve the caller's memory. A
   `bad_alloc` is one of two kinds. Either the allocator refused a valid
   request, or the request was for more bytes than any object can have; no
   allocator serves the second, and it records the bytes and the greatest
   number there can be. A `length_error` or `bad_array_new_length` requires a
   length beyond a limit of the library, or a size that is no `std::size_t`,
   with the length and the limit recorded. The witness
   `length-failure-reached` formats a rejection on a model platform whose
   string limit is 15. No run may reach undefined behaviour or terminate
   abnormally. `native_kernel_terminates` states that every call
   ends at some depth and keeps its outcome at every larger one.
5. **Composition with the model.** `refinement_suffices` is proved: the
   refinement implies `native_kernel_soundness`, that what the native kernel
   publishes holds in every model of the context, by the mechanized soundness
   of the mathematical checker (`Linear.kernel_sound`, section 17).
   `native-consistent` then follows from `Linear.kernel_consistent`.
6. **Trusted computing base.** What the statements rest on besides proofs is
   listed in `tools/formal/audit/residual_trust.tsv`: the Rocq kernel, the
   transport of the source text, the adequacy of the parser and of
   `NativeCxxSemantics.v` for ISO C++, the documented contracts of the
   standard library and of the `FrameBuffer` and `OrderedTable` primitives, the
   host compiler, single-threaded use and the stack depth the limits assume.
   The operating system and hardware remain trusted as for every C++L binary;
   see [TRUST.md](TRUST.md#55-native-kernel-correspondence-m7).

`NativeUnrClosed.kernel_refined` states the refinement once more, of a machine
that knows neither a depth nor an outcome of the interpreter.
`NativeUnrHost.source_host` reads the program from the captured bytes, starts in
every state in which a caller may call `check` or `Context::define`, and performs
one operation at a time: an access, a request for storage, a call, a turn of a
loop, a step of unwinding. Every run from such a state ends and meets no
undefined operation. What `check` publishes is the goal given, the mathematical
checker accepts it, and it holds in every model of the context. The definitions
of a Context are those that earlier calls of `define` on the same machine
appended to it. [UNR.md](../tools/formal/UNR.md) describes the host, the proof
and what stays trusted.

The first object-code comparison covers the two uses of `subtract_wide`
in `Builder::subtract`. `NativeX86Wide.v` decodes the bytes in
`NativeX86Bytes.v` and runs the supported x86-64 instructions up to the
conditional branches. `subtract_words` proves that SUB on the low word
and SBB on the high word give the converted signed difference and the
overflow test for every pair of 128-bit operands. `coefficient_bytes`
and `constant_bytes` relate the successor address and both stores to
the captured helper. The destination contains the converted difference
even when the helper returns false. Every byte outside it is preserved.

On the empty-table path, Clang branches past the two loads of the saved
constant. `empty_builder` starts after the table copy, follows the copy
of the constant and the null root test, and derives the operand registers
at that branch. It relates the resulting bytes and overflow edge to the
normal result of the entire interpreted method. Storage failures remain
possible in the method outside the instruction trace.

`builder_image` fetches instructions by their offsets in the object.
On the empty-table path, execution starts at offset 44. The root test
jumps to 222. Overflow reaches the error handler at 246. Otherwise the
stores at 388 transfer the table root from the stack and the constant
from the two live registers to the result, then set the success byte.
The trace ends at 407 before the stack check. `result_frame` proves
that these stores preserve all other bytes, including padding.
`every_constant_invocation` extends this path to method entry and,
on success, through the stack check and return. It constructs inputs
for every pair of signed 128-bit constants with empty tables on one
aligned layout. `empty_clone` follows the relocated call to the null
owner case, writes the empty table root and resumes the caller at 44.
`saved_return` checks the guard against the saved word. `return_to_caller`
recovers the return address, the result pointer, the stack pointer and
the four registers saved by the method. For an in-range difference,
`constant_method` also proves that the interpreted method returns the
exact result without an exception, even on a platform that refuses
all allocation. `constant_method_complete_inputs` supplies the input
memory for each pair.

On constant overflow at 246 and coefficient overflow at 442,
`machine_diagnostic` follows the first four handler instructions
through the call to `operator new`. The two requests are 53 and 56
bytes, respectively, including the terminating byte of each captured
diagnostic. `subtraction_stack` recovers the builder's stack pointer
in RSP even after earlier inserts and removals. `diagnostic_request`
checks the argument register, stack alignment, saved local pointer,
relative return address and preservation of bytes outside both stores.
For each request, `text_image` relates the size in RDI to the actual
NUL-terminated object literal and the captured source message. It checks
the three 16-byte chunks and the immediate tail, including the overlapping
write at offset 47 for coefficients. Both continuations reach the same
result-store block at offset 337. This byte check assumes a returning
allocator for the continuation and does not execute the heap stores.

`word_subtraction` uses each caller's two source expressions. It splits
their signed 128-bit values into words and propagates the low-word borrow
into the high-word overflow test. Distinct donor keys let the search use
the original coefficient for each row. The first fault selects the
coefficient diagnostic before the constant test. On a returned error the
proof retains the exact rejection and literal image. The operand and
remainder proofs use this split at seven calls, including the selected
operand order. `fresh_execution` uses the same result for retry agreement.

`text_demand_exact` characterizes when the interpreter requests the
same size. The string must exceed inline storage, fit the library limit
and receive exactly the requested capacity. `diagnostic_outcome` derives
that condition for the two example library limits with exact growth,
then proves the interpreted rejection or allocation exception for each
scheduled allocator decision. Execution inside the native allocator,
subsequent error construction and unwinding remain open.

The `NativeKernelSysv` modules generalize this trace to variable stack
and argument addresses. With the builder stack pointer at `s`, both
frames and the return slot occupy the interval [s − 64, s + 144).
`check_placement` checks the address bounds, alignment and separation
from this interval. `valid_setup` also checks the return word, signed
operand ranges, disjoint output and agreement of values for aliased
inputs. `site_has_layout` constructs two disjoint input locations for
every admissible stack and destination.

`replay_machine` follows the decoded prologues, branch targets, stores
and epilogues. `replay_classified` distinguishes a nonempty left root at
offset 46 in the helper, a nonempty right root at offset 89 in the
builder and direct subtraction. At either pending target it retains
the machine state for a continuation. `byte_call_source` starts with
caller bytes and relates the direct execution to the interpreted
method. A normal return restores the saved registers and returns to
the address read from the stack. Overflow stops at offset 246.

For an empty left table, `NativeKernelWalkMachine.replay_subtraction`
continues from offset 89 using the bytes in `NativeX86Traversal.v`.
It descends the left spine, follows the parent and sibling links and
visits source cells in order. Each search has a bound of six times the
tree height plus seven decoded transitions. One unit of loop fuel per
source row suffices. A request at offset 112 needs a normal insertion
return. A zero coefficient requests removal at offset 158. The machine
records coefficient overflow at 442, or continues to constant subtraction
at 212 after the last row.

`guarded_subtraction` checks offered returns for preserved registers and
eight aligned words per live right node. An insertion also needs aligned,
in-range and separate coefficient storage. A missing or rejected return
leaves the request pending. `guarded_total` proves that every modeled
entry with a linked right tree outside the frames and enough search fuel
reaches a classified stop. `guarded_completion` matches all visits on the
constant path to source heap rows. This replay takes a tree placement
and 64-bit memory reads as input. The basic guard does not check the
inserted key or previous coefficient.

For distinct operands and an empty left table, `fresh_offers` checks
the returned key, the initial zero coefficient and the value to subtract.
`screened` protects the two constants, the saved registers, the stack
guard, the return address and selected caller words. If a check fails,
replay stops at the pending request. `row_decision_exact` identifies
the first overflowing donor row by index, key and coefficient. A pending
removal requires a zero donor coefficient. Reaching the constant block
implies that every mathematical result coefficient fits. On that path,
`protected_constant_bytes` recovers the difference from the original
constants, including the wrapped payload on overflow. A normal return
restores the saved registers and jumps to the caller's return address.

`boot_agreement` relates this replay to repeated source calls on the
same scanned operands. Every source return agrees with the arithmetic
decision when replay reaches one. A source allocation exception can
interrupt the operation. For a normal return, `scan_delivery`
checks the result tree against supplied allocation events. The stronger
`scan_writes` takes only the caller's prior allocation history. It reads
the destination address from each insert response and observes whether
the instruction path calls erase. From these observations it reconstructs
one local grant per donor key and an immediate release for a zero row.
Every retained address must appear in key order in the returned tree.

`written_bytes_safe` uses the state immediately after each grant, including
temporary ones. The two aligned stores fit in the node, encode the signed
128-bit result and preserve every reserved caller and donor byte.
`series_writes` connects these checks to published results.

`machine_difference` derives each negated coefficient and the decision
to erase it from instruction replay and the initial donor. This proof
also covers a subsequent constant overflow. On a normal return,
`instruction_expression` combines the observed writes with the signed
constant decoded from the result bytes. It needs no allocation log or
comparison with an expected final tree. `snapshot_expressions` connects
the calculation to both validation passes of a captured publication and
the first pass for selected orders.

For interrupted loops, `interrupted_difference` identifies the next
donor key and proves the difference for the completed prefix. A missing
insert response leaves no observed grant for that key. A missing erase
response or a coefficient overflow still carries the new node. On
overflow the payload holds the wrapped machine value. For each completed
write and the pending update, `protect_cut` derives byte bounds from the
node ABI and that node's placement against the caller's blocks. With
an audited allocation history and a valid prefix layout it also proves
ownership and recovery for the completed writes. Extending recovery to
the pending node in every release order additionally requires room for
that node among the live allocations. `snapshot_paths` connects
the cases to the same publication and semantic truth guarantees. These
are proofs about replay. Actual callee execution, cloning a nonempty left
table, unwinding and the rest of the handlers still need machine proofs.

The publication proof retains the original observations and also runs
the replay with `address_guard`. After the existing service checks,
`guard_exact` preserves every remove response and accepts an insert
response exactly when the original replay accepts it and the proposed
node fits outside the caller and input blocks. Rejection can leave the
guarded replay waiting at an earlier request. Each replay has its own
visits and exit.

For the guarded run, `boot_space` derives the live block layout from
startup and `guarded_stores` proves byte bounds through the last observed
coefficient update without a separate placement premise. Given an audited
allocation history, `ownership_exact` characterizes the completed writes
by the remaining checks against live grants. At an interruption,
`recovery_exact` includes the pending grant in those checks. Necessity
follows from replaying the grants and drops. Sufficiency includes recovery
in every release order. An erased node can therefore relinquish its space
before a subsequent insert.

For either replay, `clock_agreement` compares the result with interpreted
`Builder::subtract` without requiring a caller history. The least
clock satisfying `below` is zero for an empty heap and one past the
largest cell identifier otherwise. From that clock or any later one,
`fresh_execution` gives a unique outcome at every completing depth and
completion at all sufficiently large depths. Each return or allocation
exception restores the operand heap and leaves the clock at least as
large. `replay_from_clock` iterates this argument for any finite number
of attempts, including retries after allocation failure. On a normal
machine return, each interpreted return agrees with the expression
decoded from the instruction writes. The clock calculation establishes
freshness in the interpreter only. It cannot certify native lifetimes.

`callable_paths` starts with the public `callable` predicate. It needs
neither a snapshot journal nor a descending heap order. It covers the
captured entry and the selected evaluation orders under each modeled
allocation schedule. The proof excludes `Undefined` and `Terminated`
on these executions, retains the caller's arguments and derives the
freshness bound at exit, including on an allocation exception. If a
pair of operands scans in the caller heap and a matching row decision
is available, `after_check` permits repeated interpreted subtraction
from the exit state. It does not assert that the checker encountered
those operands internally.

On publication the result identifies the goal and its evidence,
establishes acceptance and semantic truth in the call's own context,
and supplies the arithmetic replay proofs for the first validation
pass. The captured source execution also supplies the second pass.
For that same proposition, evidence and peeled prefix, `resumed_prefix`
uses the publication's return state on both successful and interrupted
stack replays. Given a scan of its heap, stack projection, accepted layout
and successful boot, the guarded machine trace determines the stop.
No separate row decision is needed. Every interpreted retry starts from
the preceding exit, preserves the heap and advances or retains the clock.
On a normal machine return, every returned answer equals the expression
read from that trace's writes. The replay starts after the public call.

`NativeKernelOutputPathTruth.publication_from_bytes` runs the interpreter
rebuilt from the byte input on the call's four actual arguments. It
transfers termination, exit safety and both publication passes through
the depth equality for the original call and each modeled allocation
schedule. Its entry hypothesis remains `callable`.

`NativeKernelSourceSeries.snapshot_execution` derives operational safety
from the snapshot shape. It proves that the interpreted entry terminates,
that completed runs preserve caller reads and expired references, and
that neither undefined behavior nor termination by exception occurs
in the covered runs. This also applies to the selected orders and
rescheduled calls. No logical context is required for these properties.

`checked_inputs_execute` adds bounded admission of the actual definition
rows in insertion order. It reconstructs a context with unique definition
IDs and well-founded dependencies, proves `callable` for that context and
preserves the byte interpreter's call. `series_publication` also requires
the common-depth replay to succeed before identifying any recorded return
with the interpreter result. On publication it obtains both passes and
semantic truth for the reconstructed context.

`snapshot_identity` also proves that reading the four arguments on entry
or after a covered execution determines a unique tuple of definitions,
revision, proposition, evidence and limits. The proof descends into
arithmetic facts, certificates and nested types. `identified_publication`
and `scheduled_publication` transfer the acceptance value, reconstructed
context and semantic guarantee to every description matching those reads.
The uniqueness concerns interpreter values. It does not assert that a
host byte sequence by itself identifies a live C++ object.

`NativeKernelPublicationEntry.image_execution` starts with one checked
caller image and admission of its definition rows. Every supported call
plan has a unique completion. The captured plan dispatches from the
pinned source bytes. `input_execution` applies the same postcondition to
fresh executions of a snapshot under any modeled allocation schedule.
`recorded_stages` transfers it to the recorded response only after the
common-depth comparison.

On a captured publication, `returned_stages` recovers one sequence of
parameter bindings, validation, stack reset, evidence checking and
construction. The validation generation is the length of the traversal.
The evidence prefix fits the retained capacity and the configured depth.
The two guards admit independent argument orders at their recovered
locations. Their allocation intervals and the replay of the public
entry use one policy. The proof uses the depth at which execution
completed, independently of the depth field in the request.

`retry_execution` starts the next call at the preceding exit state,
including on an allocation exception. Without intervening caller writes,
the original image suffices for every finite sequence of these calls.
Each may change the modeled allocator schedule and evaluation plan.
All publications agree on the entire result, including the revision.

#### Container storage for the checker and linear arithmetic

`NativeX86Containers.v` records Clang 22 layouts from the checker and
linear arithmetic translation units. The three `FrameBuffer` headers
occupy 32 bytes. The pointer, size and capacity start at bytes 8, 16
and 24. A linear term node occupies 64 bytes. Its key, coefficient,
left link, right link, parent and height start at bytes 0, 16, 32, 40,
48 and 56. `NativeKernelContainerOffsets` relates the captured offsets
to reads in the word model.

`load_call` scans the source expressions, checks the right table against
the decoded rows and constructs the caller image for distinct operands
with an empty left table. It reserves null, the stack, both expression
objects, the output and recorded live blocks. `loaded_native` relates
placed nodes to the captured fields and proves that initialization
preserves the output and reserved allocations. `loaded_full_visit`
relates each visited address on the constant path to a source heap cell
and recovers the scanned keys and coefficients. The construction keeps
padding intact. It does not derive the allocation history of the host.

For `FrameBuffer`, `pick_exhausted` characterizes absence of a possible
backing array in a disjoint list of live regions. It includes alignment,
a nonzero start, a representable one-past pointer and the signed byte
distance limit. During growth the previous array remains reserved.
The scoped allocator policy preserves external refusals. The reserve,
copy and move proofs tell three failures apart: a count beyond the
capacity of the buffer, which is its own `std::bad_array_new_length`,
and two kinds of `std::bad_alloc`, a request beyond the distance limit
and lack of space. The source proofs cover self-copy, unwinding,
retirement of the previous array in a heap with unique cell numbers,
clearing, popping and destruction. `resident_index` checks the live prefix and
relates its addresses to typed slots. Slots beyond the size cannot be
read through the checked index, even within the capacity.

`stacks_with_memory` carries both stack representations through the
modeled edit history to `check_under`. A sufficient capacity bound gives
an actual placement for both backing arrays. `containers_start` extends
a resident stack image with linear subtraction inputs and proves that
the headers and array storage survive initialization.
`snapshot_containers` provides `container_probe` at both modeled
validation passes, including the prefix stopped by an allocation error.
For a supplied operand scan, the probe checks the two header regions,
reserves the live blocks and distinguishes table placement failure from
an invalid site or a rejected table. For each constant exit, including
constant overflow, `built_containers_after` preserves the six header
fields in the resulting byte image and recovers access to the typed
slots. This is a property of a constructed placement. It does not show
that a particular host invocation of `check` performs this subtraction
or that its operands occupy these addresses.

`image_storage_execution` recovers the validation and evidence frames
from the completed captured call. `recorded_storage` reconstructs the
live blocks at every event boundary of a checked recording. The owner
image stays fixed. The remaining grants may change at each boundary.

`headers_from_space` selects two aligned headers beyond the last
reserved byte. If the bound for this placement fits, `place_containers`
constructs the stack image for every initial word bank. It preserves
each word containing a reserved byte. For scanned subtraction operands
in the reservation list, the table probe uses those same headers and
checks the additional caller regions. A failed bound leaves open the
possibility of using gaps in the address space.

For a fixed list and word bank, `buffer_execution` preserves array
identity, address, capacity and every header word except the binder
count. It covers both a completed introduction sequence and a copy
exception. Only the successfully inserted binders are popped. The pop
sequence reconstructs the initial projection.

`recorded_execution` links the source response and safety proof to
the list of live allocations at every recorded boundary, including
exceptional exits. For a publication, `single_reservation` also gives
one layout for the entire recorded history. It reserves the interval
from zero to the largest observed block end, split into regions whose
sizes fit `ptrdiff_t`. This includes blocks released before the return
and handles successive grants at the same address.

When that conservative layout fits, the initial and nested stack images
protect every word touched by a reservation from any of the snapshots.
Popping the successful prefix recovers the initial image on the same
word bank. The construction can leave usable holes in the address space
unavailable. The history check does not match each grant to the C++
operation that requested it.

`reserved_words_exact` identifies every eight-byte word that contains
a byte of a reserved block. `checked_regions` rejects service replies
that change one of those words. It also checks the destination of the
two coefficient stores. A single overlapping byte suffices to reject
the reply even when the service itself did not change memory.
The check uses a total word image and can examine a whole boundary
word for a partial block. Actual C++ access to padding and
uninitialized storage still requires a separate justification.

`probe_bytes` compares the raw bytes of both backing arrays and all
previous reservations with the input before header installation.
The comparison covers a pending service, coefficient overflow, constant
overflow and normal return. It includes the full allocated capacity.
`published_bytes_from_series` obtains this probe for both validation
passes from a matching source publication. For other modeled orders
that publish, it obtains the probe for the first pass. The memory model
uses typed element values. A byte representation for arbitrary element
types, a single host allocation history across calls and a proof that
every reachable execution respects object lifetimes remain open.

`recover_fields` reads the exact mathematical difference from the branch
and the payload. On overflow, a negative wrapped value identifies
positive overflow and a positive value identifies negative overflow.
Zero cannot occur on that edge. The observation includes the eight
root bytes, sixteen constant bytes and one discriminator on success.
It includes only the sixteen stack payload bytes on overflow.
`feasible_fields_exact` characterizes the observations realizable at
a given stack and destination.

`replay_sites` passes the resulting byte memory to each subsequent
entry after a normal return. The caller supplies registers, TLS and
placement for each call. The operands remain at fixed addresses and
the output stays separate. `check_series_exact` proves that an observation
list is reproducible precisely when the test succeeds, given usable
sites and identical or disjoint input addresses. A nonempty accepted
list determines one mathematical difference. Overflow ends the series
before any diagnostic construction.

The arithmetic and instruction references are the
[Clang checked arithmetic builtins](https://clang.llvm.org/docs/LanguageExtensions.html#checked-arithmetic-builtins)
and the [Intel instruction set manual](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html).
The [host check](CI.md#native-kernel-refinement-checks-m7) binds the
byte lists to one build configuration. The [entry conditions and remaining
trust](TRUST.md#55-native-kernel-correspondence-m7) limit this comparison.

`NativeCxxPermutations.v` gives each argument its source position.
`every_order` constructs an evaluation for any permutation. Selecting
an argument consumes it once, threads the current state into the next
evaluation and restores its result at the original position. A throw
stops evaluation immediately. `argument_orders` in
`NativeCxxArgumentOrder.v` allows allocation and exceptions when the
arguments preserve the caller's store and meet their contracts at each
possible allocation counter. The negative example `reordered_write`
shows a write that changes the result of a later read.

The machine takes the order of a group from the platform. Where no
operand is moved from, `among` in `NativeCxxOperands.v` moves the
fresh-cell counter on once and runs the operands in the order the
platform chooses at that point. `each_order_chosen` shows that every
permutation is the choice of some platform, and `machine_arranged`
that the run is one of the evaluations above. A call nested in an
operand asks the platform in the same way. A theorem stated for every
platform therefore covers every such order at every depth. A braced
list keeps its source order. A group with a moved operand runs in
source order after the machine has tried the other operands first. The
kernel is written so that at most one operand of such a group takes a
step and the others name objects or constants: whatever a second operand
would compute is named in a declaration before the call.
`NativeUnrOrderSurvey.counted` checks this for all 87 groups with a
moved operand. In `render`, a local holds the literal before `operands_of`
receives the two xvalues. `NativeUnrOrder.realizes_any_order` proves that such a
group ends in every order as it ends in source order.

Many results below compare a call with another order of its arguments.
That order starts where the machine begins the arguments, which
`started` in `NativeCxxOrderBridge.v` names. The heap is that of the
call (`started_memory`). The counter is one greater if no operand is
moved from, at least two are not constants and one of them acts.

`NativeKernelEntryOrder.v` finds the two calls in the initializers of
the public check's guards. They pass five arguments to
`validate_proposition` and seven to `check_under`. Evaluating these
arguments in any order gives the same outcome, including the final
state, for every environment and interpreter depth.

`NativeKernelGuardParameters.v` extracts both lists of reference
parameters and their continuations from the resolved function bodies.
The final parameter receives the converted depth literal by value.
`parameter_order` permits the value cell to be created before, between
or after the reference bindings. A defined source outcome supplies the
reference checks. The references may alias. Extending the store at its
fresh counter preserves every successful lookup, and the continuation
releases the value cell on return and on unwinding.

`validation_bindings` and `evidence_bindings` recover the same defined
outcome and store in every binding order. `published_parameters` uses
the public execution to recover both starting states and the call that
constructs the Acceptance. `dangling_binding` illustrates the need for
the definedness premise. Creating a value cell early can make a lookup
succeed at a place that was invalid on entry.

`NativeKernelCallSites.v` enumerates direct calls with at least two
explicit arguments in the resolved function bodies outside the heap
interpreter. The enumeration includes lambda bodies and local
initializers. It excludes member dispatch, default arguments and
constructor initializer lists. `split_body` in `NativeKernelSparseCalls.v`
partitions the occurrences without dropping or duplicating one.
`read_call_order` gives equality of outcomes for the first group.
`isolated_call_order` in `NativeKernelFieldOrder.v` extends the
`single_call_returns` result to direct fields, including implicit
member access. It excludes reference fields from the fixed operands
because reading their targets can depend on the store. At most one
argument can have an effect. All orders have the same normal returns.
`sparse_failures` also proves equality of outcomes unless a fixed
argument is invalid. In that case the result is either `Undefined` or
an interruption by the one other computation. `preempted_lookup`
shows how an allocation failure can precede an invalid name lookup.

`passive_arguments` in `NativeCxxMoveNames.v` proves that successful
resolution of move sources preserves the store and counter, including
for dereferences and literal subscripts. `raw_return` recovers the
ordinary operand evaluations from a completed interpreter call.
`refused_observation` shows why this implication only runs one way.
If the move source is absent, a store comparison can fail even when
the operand computations alone would have returned values.
`moved_call_returns` covers calls with one potentially effectful
argument that may move from objects. `stable_returns` combines these
with the previous groups. Every permutation reproduces the same
normal return and final state. `classified_program` proves the partition
of all direct calls, preserving repeated occurrences.

`fact_argument_order` covers the arguments of calls using the arithmetic
fact tables' two `var` helpers. An invalid name prevents every order from
returning a complete list of values. `NativeKernelVariableClock.v` proves
that each helper on a fitting integer index uses two local cells and
returns the encoded variable without requesting storage. `timed_evaluation`
adds the costs in evaluation order and places the values in their
syntactic slots, including repeated arguments. The callee starts with
the same store, counter and parameters in every order.

`completed_returns` in `NativeKernelCompletedOrder.v` combines these
calls with the groups in `stable_returns`. For a caller with live cells
below its counter, each argument permutation reproduces a normal return
of the entire call in the total execution semantics. The interpreter
keeps its parameter initialization order.

`NativeKernelObserverBox.v` follows the overloaded dereference and arrow
operators through `Box::get` by induction on call depth. Successful reads
of these places leave both the store and the counter unchanged.
`path_place` rules out a global or enumerator fallback when resolving
the base, so the proof can use the location of the object throughout
the argument. `observed_returns` uses each successful read at the same
initial state in every permutation. `covered_returns` combines this
result with `completed_returns`. `coverage_partition` accounts for every
occurrence in the inventory.

`permuted_return` in `NativeKernelGuardOrder.v` also covers calls with
arithmetic on a literal right operand, including `depth + 1`, and the
nullary `Proposition::falsity()` factory. The proof follows the captured
factory body. An arithmetic expression must return normally for its
value to be reused. `validator_return` applies this result to every
direct multi-argument call to `validate_proposition` in the inventory.

The arithmetic tables allow a different conclusion when reordering
can change which storage request fails. `row_values` establishes each
operand's result at every later counter. The same derivation shows it
is safe to start that operand first. A successful evaluation supplies
the result at its source position, while a storage failure prevents
the continuation from running.

`NativeKernelRowOrder.v`, `NativeKernelConversionOrder.v` and
`NativeKernelIntTableOrder.v` abstract the operand groups of
`float_row_at`, `float_row_from` and `int_row`. Each recovers the
captured body by conversion. A selection can reorder unsequenced
groups, including nested groups. Braced initializers retain their
order. `original_dispatch` checks the connection from `float_row`
to the two floating builders. `float_order_sound` and `int_order_sound`
prove that a return supplies exactly the optional row of the model,
including absence, and that any proposition supplied holds in every
interpretation. The proofs cover unsupported indices and type lists
and preserve the caller's store on return and storage failure. The
integer case includes the zero remainder at a zero dividend and the
refusal of the quotient row for a signed one-bit type.

`NativeCxxOperandSplits.v` handles groups in which evaluating an
operand can move an object. `selected_branches` takes each remaining
position in turn, evaluates its operand in the current store and
continues from the resulting store. A throw ends that branch at the
state reached by its prefix. `selected_single` handles at most one
action. `insert_first` in `NativeCxxOperandPair.v` factors out a
constant first operand while retaining both orders of the other two.

`NativeKernelHelperSelection.v` abstracts the operand groups of a
resolved helper. At its declared arity the interpreter grouping must
recover the captured body by conversion. Calls of any other arity
give `undefined`. `table_caller_covered` identifies each caller in
the two arithmetic files with calls outside `permuted_return` by
its resolved identifier and parameter count. Twenty helpers have
local proofs with their own operand selections.

`NativeKernelStandaloneSites.v` partitions the 37 direct sites left
after setting aside both arithmetic tables, substitution, the three
premise constructors and calls to `check_under`. It counts occurrences
by resolved caller and callee. The partition concerns syntax. The
following proofs start with the argument objects of the named functions.

* `fold_orders_agree`, `divide_orders_agree`, `remainder_orders_agree`,
  `compare_orders_agree`, `represent_orders_agree` and
  `predicate_orders_agree` compare the captured execution to any selected
  order in the function body. Both executions finish and restore the
  caller's heap. Two normal returns give identical values, even with
  independent allocation schedules. Either execution can instead report
  a storage failure. The counters can differ.
* `round_orders_agree` gives the same rounded cell on both returns
  without a storage exception. `selected_natural_guard` carries the
  selection through recursive binders and implications. A returned
  proposition must be the one obtained by stripping the natural guard.
  `selected_motive` dispatches from the captured `induction_motive`,
  starting the recursion at a signed zero converted to the unsigned
  index type. An empty result still refuses the rule.
* `selected_bound` and `selected_outside` use the original member
  postconditions, including the changed Builder cell and the level
  restored on failure. `original_member` checks the postconditions by
  conversion against `member_call_at`. `selected_linear_operands` uses
  `type_of_ok` and `values_at_all_levels` to discharge both query
  contracts for `Builder::unbounded` and `Builder::define_conversion`.
  The conversion proof distinguishes finite source and target ranges
  from conversions involving an unbounded type. Only the finite pair
  needs both calls to `floor_divide`.

Ten other sites have a result at the call itself. In
`NativeKernelIndexedSites.v`, `normalize_indices` covers the four
calls involving moves, `float_indices` the comparison and `type_indices`
the five recursive typing calls. Given the local vector binding and a
normal interpreter return, each permutation returns the same result and
state at the same depth. A move requires the library function to be
unshadowed. The vector must be readable at its current generation.
Each list of arguments comes from the resolved function body.

Three proofs start earlier, at entry to the enclosing function.
`selected_comparisons` covers the four binary integer comparisons
in `normalize_primitive` for supported integer types. It follows
the moved operand vector and the separate step counter through
return and unwinding. `selected_add_order` and `selected_mul_order`
cover the operand comparison before a possible swap in the floating
normalizer. They distinguish a failure to copy the type annotation
before the move from a later failure. In each proof the subscript
reads finish before the callee takes the arguments.

`selected_type_of` starts with the term and locals supplied to
`type_of`. It bounds the recursive calls by counting nodes in the
live term. `indexed_type_dispatch` checks that all five indexed
argument lists in `type_of_impl` take the selected path. Their
operand reads leave the store unchanged. A group that moves an
object cannot use this rule.

For `predicate`, each operand must be safe even if evaluated first.
The proof uses `feed` to retain the locations read from the operand
vector while checking the continuation once. The captured program has
four direct calls to `predicate` with two arguments. `predicate_callers`
locates both polarities in `check_under`, the test in `natural_guard`
and the bounded range in `induction_step`.

The other four calls are in `check_under`. `checker_groups` verifies
from the captured expressions that each has two actions, possibly with
a leading name, and no move sources. `branch_product` covers the
order the machine takes and an independently chosen evaluation order.
`original_branch` recovers the previous frame by conversion. At each
recursive entry, `live_choice` reads the represented evidence to select
these groups in conditional elimination and induction. Both choices
start at the first parameter of the same captured function. This covers
construction of the selected term, both implications and the call to
`induction_motive`. `branch_publication` composes their orders with the
recursive, table and traversal selections and both guards' parameter
orders. It preserves the caller on exceptions and excludes publication
of falsity.

`type_query_callers` counts seven direct calls to `type_of`. Three
occur in `check_under`, for conditional elimination, universal
elimination and an existential witness. `branch_publication` uses
the selected typing frames at all three, even in recursive evidence.
`query_publication` also follows the recursive validation of the
initial goal. Each equality uses the selected type query for both
sides. The validation bound comes from the live proposition before
parameter binding. The validator restores the locals on return and
permits unwinding before the premise buffer is constructed.

`NativeKernelUniversalPublication.v` retains the evidence and revision
through these orders. For every callable input, `captured_exit` proves
that all completed interpreter depths give the same outcome, that the
caller keeps its four arguments and that a storage failure has a cause.
`scheduled_exit` proves the corresponding caller and replay properties
at completion of the selected schedules. For each compatible context,
the same evidence passes the mathematical checker at every sufficiently
large linear fuel and the accepted proposition holds in every model.
`mixed_publications` identifies the entire Acceptance when both runs
publish. They can make different requests and need not both publish.

`live_check` computes the evidence recursion bound from the argument
in the caller's store. `proof_nodes_bound` counts the evidence in every
linear fact. Each nested validator computes its own bound from the
proposition it receives. Neither bound changes a C++ depth check.
`validate_among_premises` preserves the value and generation of the
premise stack even if validation throws. `every_nested_frame` covers
all nine evidence cases that invoke validation, including both calls
in equality elimination. The initial validator and these nested calls
can select different type-query orders.

`completed_live_check` excludes `Undefined` and `Terminated` for completed
runs in this model. `live_publication` identifies
the exact Acceptance, recovers the evidence and proves mathematical replay
and truth in every compatible context.

`system_check` reads each live evidence tag before selecting an
arithmetic system. `AdmissionOrder` schedules the two operand type
queries for each fact and the goal. A failed left query can still
prevent the right query. `TranslationOrder` also follows direct calls
to `value` from `fact` and `refuted`. `recursive_builder` handles
mutual recursion through variables, division and conversion. The
receiver's remaining fuel bounds this recursion. The conversion
arguments, the conversion type query and the bound arguments can use
different selections. `ConditionOrder` also follows dispatch through
`truth`. Facts and the goal carry separate plans. Each plan selects
orders for direct reads, Boolean operands, exact tests and repeated
product reads. `truth_from_calls` bounds recursive calls using the
live term. The bound counts leading unary negations and one final
frame. It does not replenish the receiver's translation budget.

`system_observation` proves a unique completed outcome for each
such schedule from observed inputs and caller history. `system_publication`
identifies successful results across schedules. It permits different
allocation failures. `translation_inventory` adds one site in `bound`
and three in `define_conversion` to the 12 counted by `sites_with_typing`.
`condition_inventory` adds one site each in `unbounded` and `outside`.
This accounts for 18 of the 37 sites in `system_check`.

`normal_check` also follows normalization in the reflexivity rule.
The checker reads the evidence tag from the current arguments.
`available_frames` uses the live depth and limit, including the frame
for the final depth test. The recursive normalizer can choose separate
orders for floating operations and literal folding at each depth.
The optional integer schedule checks the operation, width, signedness
and operand count before moving the vector. It covers comparison,
division, remainder and representability tests. Other cases still
use the captured primitive. `normal_execution` gives a unique outcome
at completion from a checked caller image. `normal_publication`
identifies the replay and the entire Acceptance when two runs publish.

`float_inventory` counts ten more direct sites by caller.
`arithmetic_inventory` adds seven, for a total of 35 on these paths.
The two remaining sites are in `round_cell` and `compare_lists`.
`rounding_partition`, `rounding_inventory` and `unique_comparison_site`
identify those callers in the captured inventory.

`joint_execution` follows both sites from the public entry through
normalization in reflexivity. Each normalization depth has a rounding
policy for addition, subtraction, multiplication, division, conversion
between formats and conversion from integers. The policy is independent
of the choices in the outer normalizer and literal fold. For binary
integer equality and inequality, each depth also has a sequence of
choices for nested term and factor comparisons. Other integer cases use
the previous dispatcher. `joint_publication` proves replay and agreement
when both runs publish. `joint_original_agreement` compares a publication
with one from the original checked interpreter.

Together these paths cover all 37 standalone source occurrences by
caller. Other paths to the same functions still need separate proofs.
Changing the order can change whether an allocation succeeds. The
general normal-return proof covers 761 of 971 direct calls.

`conditional_return` covers another 20 direct sites under a condition
on the caller's bindings. The 781 sites comprise the 761 above and
four in integer normalization, one in floating normalization, five
in `type_of_impl`, one in `compare_lists` and nine in folding.
The heap must stay below its allocation counter at entry. Given an
original normal return, every arrangement returns the same state and
value. The extra sites require `index_bindings` for the relevant
caller. In particular, an indexed place must exclude a map. In
`mismatched_tag_insert`, a reference tagged as a vector actually
designates a map and the subscript inserts a missing entry. The tag
alone cannot justify treating the subscript as a read.

`extended_partition` keeps duplicate sites and separates 818 of the
971 direct calls from the remaining 153. At 16 additional sites a
`std::move` cast of a read leaves the state unchanged on return.
The name must have no local binding. At two more `operands_of` sites,
`paired_return` commutes a bare xvalue cast with the other argument,
including any allocation it performs. At another 19 sites the proof
uses the actual format at the place denoted by `f`. The three literal
constructors advance the counter by three and `precision` advances it
by one. These increments are independent of the starting counter
above the live heap. `extended_result` reproduces the original normal
return at every argument permutation under the applicable conditions
in `extended_ready`. The earlier 761 sites need neither new condition.

A separate result covers 52 of the other 153 sites. In `typed_partition`
the groups have sizes 818, 52 and 101. The middle group contains 51
calls in `float_row_at` and one in `float_row_from`. Both binary
formats pass the expression checks. At each recognized call node a
strategy chooses an order by the path of argument positions and the
resolved callee. `arrange_by_complete` realizes any arrangement by
successive position selections, even with repeated operands.
Leaves use the original interpreter and callee bodies retain their
internal interpreter order.

`classified_routes` gives eventual outcomes for the original call and
for the selected schedule. Both preserve the caller heap. The counters
can increase by different amounts. If both succeed, `row_agreement`
identifies the returned values. `row_storage_cases` restricts exceptional
exits to allocation, length and array-length failures. A different
order can change which request fails. The premises include a fresh
counter, a live format binding and no local bindings hiding floating
operator names. Ten calls also require the local type `t`.
`full_row_frame` constructs the required bindings from fresh cells.
`with_reference_frame` permits the additional reference in
`float_row_from`.

`nested_partition` and `nested_counts` split off 21 more sites, with
19 in `int_row` and one each in `toward_zero` and
`quotient_product_fits`. `scan_shape` proves that recognition is
independent of width and signedness. The execution proof requires
a live integer type with representable width and unshadowed operator
names. Nine sites read the local zero. The other twelve can run
without a binding for it. `int_locals_value` restores the outer heap
on success and exceptional exit for a modeled frame containing the
type and zero. The returned operand is a value. The rows for self-division
use the same schedule proof. It resolves `Type{t}`, tracks the read
of zero and the construction of the literal one, and checks both the equality and
its universal quantifier.
`nested_row_exits` gives a common result classification for these 21
and the 52 floating sites.

At 14 further sites in `float_row_at`, `mono_results` covers the
construction of zero, one or two premises. Elements of a braced list
remain in source order. The order of arguments within each element
may vary independently. With a readable format and unshadowed operator
names, `classified_total` extends the outcome classification to 87 sites.

`recursive_count` locates all 24 direct calls to `check_under` in
the conditional return group. The last three build a base case, a
step case or an existential premise. `check_setup` requires live
parameter objects, the corresponding encoded inputs, a readable depth
and a boxed certificate. Under those conditions and the heap bound,
`recursive_orders` gives one interpreter depth threshold for every
permutation of the seven arguments. The threshold accounts for
dereferencing the box. `premise_site_exits` gives agreement in both
directions for every outcome at these three sites, including
exceptions and undefined execution. Equality of outcomes alone
cannot rule out undefined execution. `exact_counts` partitions the
971 occurrences into 821 with conditional normal return agreement, 87
with the nested outcome classification and 63 outside both groups.

`binder_partition` takes eight more occurrences from the last group.
Four call `shift` or `instantiate` recursively under a universal or
existential quantifier. Four construct the enclosing proposition.
The last argument is the checked increment or the recursive call. The
others are stable reads, and none is moved from. `final_trial_orders`
then gives source evaluation the outcome of every argument order at
each sufficient depth. The counts in `binder_counts` are 829, 87 and 55.

Under `typed_quantified` and the heap bound, `typed_ordered` gives a
common checked result for every order. `quantified_defined` excludes
undefined and terminated outcomes in the sense of `ends`. The inputs
include a live boxed body, a fitting index and a fitting shift amount
or argument. The constructors additionally require a typed binder.
`independent_refinement` permits separate orders at the recursive
call and its enclosing constructor. For a shift it requires a nonzero
amount because the zero case returns before visiting a binder.
`quantify_agreement` compares two such executions, even with different
initial allocation counters. If one returns normally, the other must
return the same value with the same caller heap or raise a storage
exception. The counters may differ.

For the other eight substitution sites, `paired_exact` identifies six
connective constructors with boxed proposition arguments and two
equality constructors with a type and two terms. Each child may use
the machine's order or a separate permutation of its arguments, and
so may the outer call. Under `walk_scope` and the input frame,
`pair_executes` checks the result against `checked_pwalk`.
`returned_pair` identifies a successful value with the corresponding
mathematical shift or instantiation.
If a child computation overflows, `pair_failed` permits a substitution
exception or a storage failure. A successful alternative rules out
substitution failure by `pair_agreement`. The two executions may still
differ in storage failures and allocation counters.

`substitution_safe` excludes eventual undefined and terminated exits
at all 16 substitution sites under their typed premises. Across the
971 direct calls, `paired_total` counts 829 with conditional normal
return agreement, 87 with nested row classifications, eight with
paired substitution results and 47 outside these groups.

The four remaining sites inside `check_under` construct a select term,
two conditional elimination goals and an induction motive.
`elimination_node_orders` starts with an encoded proof, its decoded
terms and proposition, and fitting representations. It locates the
current generation of the conditional payload. Given the matching
branch pointer and name resolution, it covers the ordered copies of
the three list elements and permutations of the call arguments.
`motive_node` similarly derives the integer binder and boxed body from
an encoded universal proposition. Its postcondition constrains a
present motive and permits absence.

`through_counts` leaves 43 of the 971 occurrences outside the four
groups of 829, 87, eight and four. `shared_exits` gives termination
and a common postcondition for 107 sites under `post_ready` and a
heap bound. These comprise 87 row sites, 16 substitution sites and
four in `check_under`. Eight of the substitution sites are already
among the 829. For the rows the theorem covers the selected nested
schedules. For the other 20 it covers all permutations of the outer
arguments. `plans_defined` excludes eventual undefined and terminated
outcomes and `plan_heaps` preserves the caller heap on return and
exception, allowing allocation counters to grow.

`cast_result` extends conditional return agreement to 17 occurrences
with at most one action outside fixed expressions and unshadowed
`std::move` casts. Five of them, in `f1`, `f2`, `all2`, `all3` and
`induction_step`, move a local that the function declares for the call.
This is a result about argument evaluation.
`bit_scopes` resolves the global bit type in the four integer and
floating point test functions. `bit_result` adds these four sites.

The two calls of `divide_magnitudes` inside division and remainder
evaluate the magnitudes of fitting signed inputs and take the two
output addresses. `magnitude_result` includes those calls. The
argument computations advance the allocation counter by four.
Given a nonzero divisor and the specified fresh input and output
cells, `division_site_unwinds` covers the source call and every
outer argument order. It reads the unsigned quotient and remainder
before releasing the frame and restores the caller's heap.
`division_twice` composes two such executions. The separate
`decoded_division` result reconstructs mathematical signed division
and remainder. Converting the results back into signed host values
still requires the corresponding bounds.

`magnitude_totals` counts 852 conditional return sites, 99 sites
with other postconditions and 20 outside both groups.

Seven additional occurrences bring the split in `limits_totals` to
859, 99 and 13. `vector_replay` covers the comparison of the two
operands in representability, the subscript of the primitive argument
in conversion and the multiplication by minus one in the bound
calculation. These require the corresponding vector bindings or a
local cell for the product.

At the call to `rne_j`, `rne_exact` gives one result, heap and final
counter for source evaluation and both argument orders. This uses
the parsed resolution of unsigned, the 128-bit significand, sticky bit
and checked shift count. `sticky_bypass` needs only a true sticky bit.
Given a fine cell for a positive rational and the gap computed by
the rounding model, `qr_site_value` connects the call result, after
decoding the carry and checking the exponent, to `round_pos`.
`qr_correct` derives the overflow threshold and uniqueness of the
nearest result with ties to even.

For the two calls of `floor_divide` in conversion, `floor_exact`
covers the machine's evaluation, orders of the bounds in the
subtraction and orders of the difference and the modulus.
`divide_total`, `remainder_total` and `floor_divide_total` rule out
exceptions for the modeled operations with their stated bounds.
`count_executions` composes the lower and upper expressions including
the negation. `counts_exact` shows that their inclusive interval
contains precisely the wrap counts realized by converting some source
integer, including both endpoints. The composition assumes the source
and target type bindings for machine widths and reads the two
expressions in sequence. It does not include insertion into the
enclosing variable table.

For the upper constraint in `Builder::outside`, `above_orders`
relates both orders and the source call to the same callee on a live
payload of a successful expected value and the successor of the
integer maximum. `above_finish` covers the resulting filtered rows,
checked constant, error value and storage exceptions for a fitting
expression.

`scale_totals` now counts 862 sites with conditional return
agreement, 100 with other results and 9 outside both groups.
`predicate_call_orders` covers the three equality calls in
`predicate` given the corresponding live branch frame. Two calls
also have return agreement. For the third the temporary term may
require allocation. The result on success agrees, but neither a
common final counter nor the same occurrence of failure is required.
`not_walk_result` counts four additional path steps per removed
unary negation. `live_predicate` starts from a fitting term in a live
place. It provides the path, the parsed call and the result for a
modeled frame with fresh flag, term and primitive pointer cells.
It leaves correspondence of the enclosing loop open.

At the call to `Builder::scaled` in `Builder::unbounded`,
`scaled_execution` gives the same completed outcomes for the
source and all argument orders with the selected pointer and live
operands. `product_segment_safe` models the initializer of
`varying`, the null check and the initializer of `product`.
It skips the call exactly when both coefficient maps are nonempty.
For fitting inputs with increasing keys, a successful expression
has increasing keys, no zero coefficients and the mathematical
product value under every assignment. The segment restores the
caller heap, including on allocation exceptions. It ends before
conversion of either branch to the enclosing function's return type.

Three calls of `implies` in `nan_operand` and `finite_not_nan`
use a local operator and, in the first function, an operand index.
`nan_row_runs` connects the parsed return expressions, including
`all2`, to rows 2 through 9 of `FloatFacts.float_row`. Source
evaluation and the nested choices produce the specified proposition
or a storage exception. The theorem needs the corresponding frame,
unshadowed operator names and a fitting index where used. It
permits different counters and different occurrences of failure.

`checked_exits` gives a shared postcondition for each of 111
occurrences under the corresponding input and selection premises.
These include the 107 previously classified occurrences, the
predicate comparison with a temporary and the three implications.
The postcondition preserves the caller heap on success and exception.
Eight occurrences overlap the conditional return group.

The integer helpers `all2` and `all3` bind the statement under the
outer binder to a local and move it into the call that adds that
binder. `quant_exact` compares completed outcomes of all four calls
in the two bodies under each argument order, including a failed
allocation after moving the proposition. The first operand can still
read the type in the trial that masks the proposition. The second
operand names the proposition, the parameter at the first call and the
local at the second. `quant_exact_now` and `inner_exact_now` identify
the outcome with that of the call on the two values, at every depth.
`nested_quant_frame` allows independent choices at the two calls. From
a live type reference and fitting proposition, it gives the same
outcome at every depth and restores the caller heap on release of the
local and of the modeled parameter. `quant_totals` gives 862
conditional returns, 103 other occurrences and 6 outside the two
groups.

`existential_unique` identifies the same completed outcome for the
parsed return in `existential_premise` across the modeled choices
inside the shift, implication and universal constructor.
`live_conversion` projects the format from the first element of
a live two-element subspan, binds the caller locals and reads the
integer type from the second element. The result of the call to
`float_row_from` agrees with the optional modeled row or reports
allocation failure. This does not establish entry into that branch.
`format_totals` gives 864 conditional returns and 105 other sites.
`after_types_shape` identifies the two remaining occurrences in
`float_row_from`.

`equation_exits` gives a shared conditional exit specification
for 113 sites including eight from the conditional return group.
`scheduled_expression` connects the modeled factory schedules for
float rows 2 through 9 and 27 through 29 and integer row 9 to
the soundness proofs of the corresponding fact tables. Under
`valid_expression`, `returned_expression` preserves the caller
heap and identifies a proposition true in every interpretation.
The schedule descends at most 18 levels and uses source execution
at the cutoff.

`comparison_runs` adds the integer-to-float monotonicity and
round-trip expressions in `float_row_from`. `conversion_returns`
identifies the first two parsed returns. `fact_returned` now
covers 14 fact expressions under the stated typing, scope and
precision conditions. List initialization follows lexical order.

`observed_exits` uses the successful store comparison after masking
the objects named by an operand. It permits a neighbouring read from
a different root before or after that operand. The calls in
`induction_step`, `f1` and `f2` that take a type do not need it. The
function declares the type before the call and moves it there, so one
operand takes a step and the others name objects. `step_order` and
`step_orders_agree` cover the universal constructor in
`induction_step` for every heap. For `f1` and `f2`,
`floating_order_exact` equates each argument order with a call on the
same resulting heap and argument values, at every depth, given
successful moves. `helper_declares` gives the cell that the declaration
of the type makes. `framed_order` constructs the argument list from
fresh parameter cells for both helpers. The modeled frame releases
those cells and the type on successful return and on allocation
failure, restoring the caller heap.

`classified_partition` preserves multiplicity across all 971 direct
calls. `all_site_cases` has two conclusions with different premises.
For 864 occurrences, a successful source evaluation with the stated
bindings implies the same returned value and state for every modeled
argument permutation. For 107 others the checked schedules have
a common exit specification, including allowed exceptions. Eight
additional occurrences in the first group also have checked exit
proofs. `checked_family_runs` excludes undefined and terminated
outcomes for these schedules under their input conditions. The
partition leaves the conditions at reachable calls open.

These results permute the arguments of one call. A direct call that is
itself an argument runs in the order the platform chooses for it, so
they hold whatever order that is. They do not compare the results of two
platforms. A nested call with a moved operand keeps source order. At
most one of its operands takes a step, so its other orders end alike
(`NativeUnrOrder.realizes_any_order`).

`every_permutation` combines the two groups. Given `recorded_site`,
a fresh counter and a successful source evaluation, every permutation
of the outer argument evaluations has a modeled run. Every such run
either returns the source value or raises a storage exception. In
both cases the resulting heap equals the source return heap. The
fresh counter can differ. The stronger exact-state result still
applies to the first group. For the 115 sites with checked schedules,
`checked_outer_prediction` obtains a common result specification
before the source runs. A prediction of `None` means substitution
failure. An empty optional value can itself be a normal return.

`direct_sites_clean` checks the syntax of the argument expressions
at all 971 occurrences. For the depth argument, `valid_environment`
requires callbacks to preserve outcomes at greater interpreter depths
and to justify storage failures by a service request. It follows
automatically for environments without callbacks. `install_valid`
covers ordinary and recursive local lambdas with clean bodies and
valid captured environments. `scoped_parameters` and `block_preserves`
show when continuation agreement on valid environments suffices
through parameter binding and sequences of declarations.

Under this environment condition, `finite_direct` and
`finite_selection` extend the return result to every completed
execution at a finite depth. They also require a platform service
witness for each storage exception. `order_cutoff` gives a single
threshold per terminating evaluation at a fixed state and order.
Smaller limits give no answer and larger limits preserve the exact
outcome, including the counter. `orders_deliver` derives a threshold
and an outcome for each outer choice at the 115 sites under
`comparison_ready`, even when the predicted outcome is exceptional.

`adaptive_order` selects from the remaining operands after each
successful action. The policy sees the intermediate state and the
earlier values in reverse visit order. Its index is capped at the
last remaining position. It cannot inspect the interpreter depth.
`ballot_membership`, `ballot_count` and `ballot_distinct` enumerate
exactly the positional choices, including separate positions for
identical operands. With stable operand actions, `adaptive_equivalent`
relates correctness for all these policies to `all_orders`.

`probe_factor` separates evaluating arguments from invoking the body.
`probe_parameters` recovers the visited values from the actual
parameter vector. `throw_position` identifies the evaluated prefix,
the state at the throwing action and the remaining operands.
`itinerary_replay` reconstructs a completed choice trace at every
depth, including earlier cutoffs, for any final continuation.

Under the same freshness, recorded site, valid environment and
successful source premises as `finite_permutation`, `recorded_profile`
gives one script per policy and starting state for all depths.
`recorded_peak` exhibits a script attaining the least common depth
bound. `recorded_origin` locates an allocation exception in the
arguments or the body. An early throw fixes the cutoff before the
body runs. When the body runs, the cutoff is the maximum of the
argument and body cutoffs. This covers the outer argument actions.
Nested calls inside an action run as the platform orders them.

These results allow a storage exception. No platform rules it out for
every request, since each refuses an array of more than `size_max`
bytes. `NativeKernelRunRequests.grants` asks the platform to serve the
requests of one run alone, those that `NativeUnrMachine` makes when it
performs the same text. `refused_request` proves that a storage
exception of the interpreter answers one of them. `grants_replay` is the
premise for the replay of a site by one policy. Under it
`adaptive_uninterrupted` gives the value and the heap of the source call
from one depth on, common to all policies that the platform grants, and
`granted_prediction` the predicted outcome under `comparison_ready`.

Each premise is met by a platform that has storage only for the
operations at which the run or the replay asks. `check_granted` computes
one for the call of `check` on `1 + 2 = 3`, and by `site_granted` it
also grants every replay of the call of `check_under` in that run.
`product_granted` computes one for every replay of a call of `p2` in
`int_row`, whose two nested calls run in either order. Without storage
at the last operation at which it asks, the first run ends in an
allocation failure and the platform does not grant it
(`short_not_granted`).

`examine` checks positional scripts in sequence, returning the first
failure with its reason. `examination_criterion` relates success to
both completion at the tested depth and the exit predicate at every
depth, provided that a greater depth never changes an outcome. The exit
predicate is a test of the final state and of the value or exception.
Equality with the predicted result, heap restoration and service
evidence come from the separate delivery proofs. These are model checks
at a given starting state.

`grouped_params_exact` permits arbitrary permutations within each
consecutive group of resolved references bound to locations or xvalues.
A value parameter or a temporary ends the group. The interpreter retains
the original order of evaluation of argument expressions and defaults.
`grouped_depth` allows a fresh selection at each recursive call and
preserves the interpreter's result at every depth, including exhaustion.
Among 309 non-heap bodies with resolved return kinds, 48 have adjacent
resolved reference parameters. Of these, 29 take only references and 19
have mixed signatures. `pair_witness` checks the actual parameters and
arguments in matching positions. This inventory does not imply that
every invocation supplies two adjacent locations. For a batch with a
successful preflight, `grouped_uniform` gives one depth threshold and
one trace, including the final state, for all such choices.

`crossed_depth` also permits a value conversion at any position in
a permutation of direct reference checks. Exactly one parameter is
passed by value and its resolved type must differ from `RSpan`.
`automatic_hit` and `automatic_only` characterize when the interpreter
can use that order. The check covers the actual reference locations,
the heap counter and the argument being converted. It permits prvalues,
copies and scalar moves. A failed conversion need not allocate the
parameter cell. Existing cells retain their contents on a successful
conversion, even if a copy advanced the counter. When the check fails,
`cut_params` retains the separate groups above.

Of the 309 bodies, 39 have this parameter shape with at least one
reference. Eleven also have adjacent reference parameters, giving 76
distinct candidates for the two scheduling rules. `crossed_uniform`
preserves the batch trace under a fresh choice on each call.
`future_guard_needed` illustrates the lifetime condition. Delaying a
reference to the next unallocated cell until after the value is stored
would turn `Undefined` into a successful read of 40.

`divided_depth` composes those rules on consecutive groups of any
sizes. Each group checks its own inputs in the state left by earlier
groups. The relative order of value conversions stays fixed. The
continuation keeps previous parameter cells alive and releases them
on return or unwinding. `second_stop_any_order` covers the case where
the second text copy fails after the first has succeeded.

For groups of one or two, `packed_best` maximizes the number of disjoint
adjacent pairs satisfying the signature test. The 309 bodies contain
101 such pairs across 92 bodies, including all 76 previous candidates.
Sixty bodies admit a mixed pair. Two admit two disjoint mixed pairs.
These are static counts. In particular a prvalue bound to a reference
can prevent reordering at a specific invocation.

`checked_moves_exact` removes the restriction to scalar moves when
the checks in both orders succeed. The early references are checked
against the input heap. `converted_store` determines the heap after
a successful conversion, including the write to the source of a move.
The late references must be valid in that heap. In `deferred_guard_needed`
the reference designates an element of a vector that is empty after
the move. The original binding succeeds and an unchecked delay gives
`Undefined`. Even after a successful binding, a later read can fail.

`span_or_move_exact` handles a span over a temporary vector by keeping
the vector alive around the parameter cell. The tests in
`NativeKernelSpanTemporary` cover an in-call read, cleanup after an
exception and failed reads after release. A span over a vector xvalue
borrows it without the source write. With spans the signature inventory
reaches 106 disjoint pairs in 93 bodies, including all 92 above.
`composed_public` compares the entire public result at every depth for
any composition of initializers proved equivalent to `bind_params`.
`composed_uniform` gives a shared depth bound after a valid preflight.

`immediate_expression_exact` addresses a different step. A selection
can evaluate an argument and immediately bind its reference before
evaluating the next argument. The proof covers direct calls with
complete argument lists, free or static dispatch and noninterfering
inspections. Each inspection yields a location or xvalue in the same
state, or gives `Undefined`. The proof includes `noexcept` and compares
the entire result at each depth. `named_permutation` applies this
to 11 direct sites if the names identify objects or references in the
caller's environment. `field_permutation` also covers nested field
accesses rooted at such names. The partition counts 12 more sites,
giving 23 of the 971 direct sites, all with at least two operands.
These 23 can overlap the normal-return inventory.

For these sites `field_entry` separates initialization from execution
of the body at every positive depth. `refused_plan` distinguishes an
undefined operand, an unresolved reference plan and a failed check of
an actual binding. Under the local name conditions, `decline_terminal`
shows that failure to obtain an entry plan gives `Undefined` for every
platform. If the check succeeds, the body starts with the activated
names in the same store. The body can still give `Undefined`.
`preflight_memory` preserves this classification when the environment
and heap are unchanged, even if the allocation counter advanced.

The staged model splits evaluation of each argument from binding its
reference. A policy can choose the next available step from the current
state and the history. It can defer a binding while another argument
runs. `staged_property` reduces such choices at a given depth to a
finite list of schedules. A failed stage ends the attempt trace, so
different schedules can have the same observed prefix.

For the 23 field sites, `preflight_task_execution` gives the same
entry test and guarded body for every policy under the name check.
`preflight_task_fault` identifies an offending operand if entry fails.
Once entry succeeds, `field_issue_replay` reproduces each schedule in
full, even when the body later fails. `field_plan_counts` counts 390
site and schedule pairs across 20 two-argument and three three-argument
sites. In 58 pairs each evaluation is immediately followed by its
binding. The other 332 defer at least one binding. These counts describe
the modeled choices. Matching native lifetimes, effects and ordering
rules remains open.

The 23 sites retain their original caller scope. At 20 sites with
mandatory operands and explicit roots, `strict_execution` derives the
local names and a live preflight plan from a positive-depth expression
evaluation that excludes `Some Undefined`. With unchanged operand count,
`explicit_execution` covers the two additional explicit sites.
`scoped_stages` and `scoped_routes` use the actual call environment
at all 23 sites with unchanged operand count, including reads through
`this` in `Builder::normal`. The latter derives a live plan and exact
replay at the observed depth and store under the same execution condition.

For two immediate value conversions, `eager_exchange` compares the
parameter cells in both initialization orders when a binary expression
reads the two local names. The operation must be independent of the
other heap cells. Its outcome can still depend on the allocation
counter and the depth. `both_integer_orders` extends this calculation
to a direct return in a free or static function, including short
circuiting, result conversion, cell release and `noexcept`.
`signed_safe_iff` gives the exact definedness test for the modeled
two-argument `int` function and its 18 integer-result operators.
The comparison category from `<=>` is outside that result type.

For the parsed `checked_index_add` in `kernel/src/substitution.cpp`,
`index_only_result` fixes the eventual outcome in either parameter
order. It restores the input heap, advances the allocation counter by
two and either returns the sum or raises `SubstitutionFailure`. This
uses readable index arguments and a fresh counter. The direct calls
occur once in term shifting and twice in each proposition traversal,
when entering a universal or existential binder.

`plans_correct` composes those choices across the four recursive
`shift` and `instantiate` bodies. Each entry can select an order and
a child plan from the function identifier, argument handles and state.
Plans are well founded. A leaf resumes the source interpreter.
`clock_plan_unbounded` exhibits a plan with no uniform bound on the
number of choices over all possible input counters.
`plan_source_agreement` compares the eventual returned value or
exception with the original interpreter when neither computation
encounters a storage failure. It does not compare the final counters.

For the five direct calls to `checked_index_add`, `index_guaranteed`
gives a common depth beyond which every modeled schedule produces the
same result. This includes evaluating each operand immediately before
binding its parameter in either order. The heap is preserved, the
counter advances twice and the result is the sum or a
`SubstitutionFailure`. At smaller depths the interpreter can run out
of fuel. Every completed result still agrees, so `finite_index_safety`
excludes both undefined behavior and termination by `std::terminate`
in these runs. The proof requires the live bindings and index ranges
in `index_precondition`.

`decode_exact` relates the integer decoder to the byte representation
in either byte order. `image_exact` checks those fields and the actual
storage blocks in ownership order. Blocks need not occur in address
order. The check allows spare capacity and tests disjointness, alignment,
extent and the platform's string limit. `inputs_exact` relates these
observations to the four arguments. References can share storage.
Each reference checks its cell generation and can project from an
initialized subobject inside a partially initialized object.

`image_execution` derives termination in the interpreter and preservation
of the input store from a caller history and these observations.
It covers every completed depth of the captured call and the eventual
outcome of each selection in `live_check`. `image_acceptance` recovers
the exact proposition, the replayed evidence and truth in every model
of each compatible context. `observed_exits` extends the guarantees to
finite sequences of calls interleaved with caller actions.
`trace_preserves_expiry` rules out reading or writing through an expired
reference after such a sequence. The image contains the integer fields
and storage blocks of the model. Relating them and the caller history
to every reachable host execution remains open.

A second entry path reconstructs storage from allocation events.
A grant must use the next lifetime number and fit between the live
blocks. A release must match both the lifetime number and the base.
`surviving_grants` characterizes the live list by the complete input
log. A freed address can be used again with a fresh number. Even
equal zero-length blocks are tracked separately.

`recorded_image` takes the owner's lifetime numbers in storage order,
checks the recorded bytes, extent, alignment and string limits and
returns every unselected block as a reservation. The optional
`complete_ledger` check instead requires an exhaustive list.
`recorded_after` shows that for an accepted extension of the log,
the original owner image can be recovered with the same bytes and
numbers exactly when no selected allocation was released.

`subtract_after` puts these reservations into the subtraction replay.
`capacity_is_maximal` shows that a failed search filled as many node
slots as any valid placement could fill. `prefix_unwind` releases an
interrupted prefix in reverse order. `repeated_reservations` restores
the same active list and owner image across temporary node batches
while counting only the successful grants.

`recorded_subtract_account` starts with a checked image, matching
source trees and a checker donor. If the modeled local copy returns,
the proof distinguishes a failed placement from a fully booked copy.
A failed placement gives a maximal prefix of grants and its cleanup.
On a full placement, `clone_booking` numbers the nodes in copy order
and `paid_rows` threads one arena through the subtraction. A key hit
does not request memory. A successful miss adds one grant and erasing
a zero releases the lifetime number of that cell.

`delivery_clock` equates the increase since the copy with the number
of checker row requests that succeeded. `denial_diagnosis` uses the
arena before cleanup to explain the final refusal. If the platform
permits that request, no address can accommodate another node.
`delivery_success` identifies the tickets of the exact result rows.
On failure, including constant overflow, the exit releases the copy.
`account_run` preserves the caller image at every prefix and recovers
its original reservations after disposing of the result in any order.
`restored_stale` covers even tickets erased during the traversal.

`observe_pair` checks the recorded image, the two borrowed paths and
the typed trees. `cell_ticket_alias` relates tree cells to the original
allocation tickets. A scoped replay preserves both borrowed snapshots
and adds only its outstanding blocks to the outside reservations.
`observation_no_leak` characterizes when the original observation,
including those reservations, is recovered.

For scalar nodes `measured_clone_spec` follows the source constructor
in traversal order. The schedule includes the refresh calls. Copying
a table of size N successfully advances the clock by 9N + 2.
`predict_copy` checks the original node service at the scheduled
clocks and counts available placements. `planned_local` models a
service that also refuses the first request beyond those placements.
`predict_return_iff` and `predict_raise_iff` cover that service.
`observed_constructor_time` proves that a successful planned copy also
succeeds with the original service at the same interpreter depth.

`builder_ledger` replays a series of successful Builder responses.
Each replay settles its temporary allocations, including on refusal.
At every cut `series_inside` bounds outstanding local blocks by the
sum of the input table sizes, independently of the series length.
`retry_log` reconstructs tickets after successive constructor throws
using the clock returned by each attempt. With sufficient space and
a service that grants all requests after a cutoff, `builder_after_retries`
connects a successful retry to the Builder payload. Without sufficient
space `observed_saturation` permits arbitrarily many failed attempts
with both input tables intact.

`subtract_diagnostic_spec` follows the captured Builder body, including
insertion into a missing row, zero removal and both error returns.
For strictly increasing keys the donor visits a variable at most once.
`first_fault` therefore compares each donor entry with the corresponding
original coefficient. `fault_unique` identifies the first failing row
by its index and the representable prefix before it. If the rows fit,
the remaining check is the constant difference. `observed_return`
identifies every returned value with `predict_answer`, including the
precise malformed-primitive diagnostic. Allocation can still raise,
including while constructing its text. `error_results` distinguishes
that exception from an earlier node refusal in the two reported runs.

`source_prediction` checks the original modeled constructor service.
`service_layout_iff` proves that its first decision, including the
number of grants, refusal clock and exception, matches the limited
service exactly when all preceding grants can be placed. Both can
refuse the first request beyond the available slots. `missing_position` identifies the
first original grant that has no slot when the decisions differ.
`source_prefix_iff` links the actual grant prefix of a replay to the
unchanged modeled constructor. On success it uses the same depth and
returned state. On failure it compares the refused request and exception
without assuming equal final clocks after unwinding.

`assess_replay` checks a history, borrowed operands and a sequence of
table clocks. It distinguishes an invalid history, unreadable inputs,
a clock below the table bound and a capacity shortfall. `checked_shortfall`
identifies the first affected attempt and the exact missing request.
`assessed_subtraction` and `assessed_history` cover every outcome of the
modeled Builder for a covered sequence, with the original constructor
prefixes, a peak bound at every cut, retirement of temporary tickets
and preservation of both inputs. `coverage_after_drop` distinguishes
freeing a selected input from freeing an unrelated block.
`assessment_after_replay` restores the check for any later clock list.

For a scoped allocation log, `high_water` computes the maximum number
of local blocks at any cut. `peak_exact` proves that this is the least
valid bound, and `peak_achieved` gives a cut that attains it. A drop
returns a slot to the pool. Reusing the slot gives the new occupant
a distinct lifetime number. When there is too little space for table
nodes, `shortage_boundary` identifies the shortest prefix that cannot
be realized on the starting inventory. `shortage_source` identifies
the grant at that boundary.

`repack_nodes` assigns addresses to a log of interchangeable node
requests. It keeps the grant and drop order and each lifetime number.
`repack_complete` proves that the search succeeds whenever such a
node log exists. `repack_firstn` shows that subsequent requests do
not change earlier choices. `address_minimum` applies to any alternate
node log with the same ticket sequence. It counts distinct base
addresses needed across the run.

For a covered subtraction history, `assessed_layout` builds one pool
for all the arithmetic replays. The least size is the largest peak
of any one attempt, bounded by the combined input row count.
`replay_water_boundary` identifies constructor interruption from the
peak and gives the exact number of grants in that case. `replay_recycle`
recovers the whole pool at each attempt boundary. `replay_snapshot`
preserves the live ticket numbers and both table snapshots at every
cut. The replay still uses its own table clocks. The new addresses
apply only to the allocation log, with no change to source pointers.

An address can refer to several successive lifetimes. With positive
extents, `positive_log_iff` recovers the legal sequence of tickets from
the placement and release addresses. As `raw_ambiguity_after_reuse`
shows, this cannot distinguish an expired reference from a reference
to a later allocation at the same address. Even a single instant can
have several zero-sized reservations at one base.

`audit_lifetimes` checks a release against both the base and the
zero-based position of the original grant. `lifetime_unique` recovers
the one such history for each valid ticket log. `lifetime_storage_exact`
characterizes a successful read by a valid history, distinct positions
of grants without a matching return, and the checked image formed
from those grants in owner order. `lifetime_image_residual` identifies
every unselected live grant. `lifetime_layout` preserves release origins
when assigning a minimum pool to covered subtraction replays.
`lifetime_publications` carries the same history through repeated
calls and obtains semantic validity for each published proposition.
The host must supply faithful references, inputs and call executions.

The caller history can be checked from a finite program of scope
changes, writes and storage responses. `checked_history_iff` proves
both directions. `diagnose_exact` identifies the first failing
instruction, the preceding state and the cause. The comparison
includes exception payloads. `borrow_window` determines the first
point where a current reference expires. A current generation alone
does not ensure that a subobject still exists. `current_cell_lost_path`
exhibits a successful replacement that removes the path.

`locate_inputs_exact` checks the four roles by searching all cuts
of the argument paths and all matching owner slots. Equal-valued
objects can have separate slots. `sole_candidate_exact` characterizes
uniqueness. `universal_slot` preserves one witness per role across
every successful prefix of a permitted ordering when the program
leaves the selected owners intact. In particular, a sibling write
can preserve the leaf while changing an enclosing owner.

`exchange_edits` commutes two writes to different cells or to
divergent paths that preserve each other's expected generations.
It accounts for canonical pair labels when a write replaces a map
row. `mixed_order_coverage` proves that selecting pending instructions
by rank realizes exactly the orders obtainable by these adjacent
exchanges. `edit_plan_minimum` proves that the resulting script
uses a minimum number of exchanges. `plan_replay` preserves the
final store or failure in any surrounding program. `request_clock_fixed`
preserves each request position and its service response.
These results concern replay of caller instructions, separate from
the evaluation of operands inside the kernel.

Two snapshots determine whether a caller history exists.
`store_boundary_exact` checks the stack order, clock and surviving
generations. It rejects a missing lower cell under a surviving newer
cell. `boundary_script_exact` constructs a replay and
`history_cost_lower` proves that no shorter one exists. The cost counts
clock increments, old roots that disappear and the writes needed to
restore the target cells. `work_excess` accounts for temporary scopes
and extra writes. `endpoint_loss_agreement` determines whether a
reference expired. Different valid histories can lose it at different
steps.

`journal_factor` separates caller programs from checks of the recorded
calls, owners, lifetime log and responses. `snapshot_durations` checks
a proposed number of edits in each gap. `snapshot_total` checks a total
without requiring a split. `planned_journal` preserves the check in
both directions when a plan exchanges independent writes within gaps.

`check_series` takes the recorded calls, final store, final lifetime
log and a depth cap. `choose_depths_spec` characterizes all valid
starting clocks and per-call depth vectors. `series_budget_exact`
decides whether the calls can be replayed within both an edit budget
and a depth cap. The largest admissible starting clock minimizes the
number of edits. `series_bottleneck` identifies a call that needs the
least common depth when that depth is positive.

`series_verdict` distinguishes a pending computation from a mismatch.
A completed mismatch excludes every depth. `first_verdict_complete`
proves that some finite depth resolves every finite log and relates
the result to the existence of a modeled source history.
`series_acceptance` recovers the evidence and semantic truth of each
published goal at a matching depth, given its context interpretation.
The result covers the source interpreter and the stated caller model.
It still requires correspondence between the recording and the host.

`snapshot_orders` starts with the store boundaries, live owner images,
argument slots and lifetime log checked by `snapshot_shape`. It derives
the entry conditions before comparing any recorded answer with the
interpreter. It proves that the source interpreter finishes
and every order in `system_check` reaches an outcome under each
modeled allocation policy. The safety result excludes `Undefined` and `Terminated` for
every completed source depth and the eventual outcomes of those orders.
It preserves the caller's reads and keeps expired references expired.

`publication_from_series` identifies the recorded result at a matching
depth. It relates the guard executions to the certificate replay and to
truth in every model of every compatible context. If another modeled
order or allocation policy also publishes, it publishes the same
proposition and revision. A different policy may instead raise a
storage exception. This theorem uses the interpreter's guard trace.
The comparison with selected orders covers their verdicts and stack
replays, without equating their internal execution traces.

`second_refill` tracks both backing arrays from the validation pass
through clearing and the next traversal of the same binder prefix.
At equal stack contents the projected headers, addresses and block
lists agree for a fixed placement and initial memory. Unwinding
recovers the empty projection. A failed copy preserves the arrays
and records the completed prefix. A successful projection still
needs suitable header addresses and space for the arrays.
`published_physical` and `guarded_acceptance` describe these modeled
storage obligations. Neither establishes that the host emitted the
projected memory image.

`recorded_publications` relates repeated public calls to one allocation
log. Caller changes between calls can release and replace objects.
During each call the log must preserve the selected lifetimes. Under
this condition the proof recovers storage at both boundaries, proves
the modeled exit guarantees and interprets each published acceptance
in every model of the corresponding context.

`check_caller` validates the live cell stack and then the argument
temporaries in occurrence order. It checks all four slots against
the requested values. `checked_view` recovers the original bytes and
blocks of a slot. The two offsets can differ. For example, an empty
vector contributes a reservation and no integer fields. Two valid
references with the same root and path share one view. Two by-value
arguments are separate occurrences even if their values are equal.

`public_placements` projects a successful node plan for the whole
image onto every argument. If an argument alone leaves no space for
the requested nodes, `public_exhaustion` excludes a plan for the
whole image. Both results concern the reservations supplied to the
model. Completeness of these reservations on the host remains open.

`execution_from_stack` gives a unique completed outcome for each
captured or selected call plan when the caller check succeeds. For
the captured interpreter it also covers every depth that returns
an outcome. `run_checked_series` builds an execution for any finite
list of plans on the same input image. There is a common interpreter
depth above which the entire list produces the same events and final
state. Each call starts at the preceding exit state, including after
an exception. `series_storage` preserves the caller's memory and
permits the allocation counter to advance. `series_agreement` compares
publications across two series with the same request, including series
with different valid images and starting states. `series_refuses_countermodel`
uses a model of a compatible context where the requested proposition
is false. Every normal return then refuses the request.

`checked_mixed_batch` permits a different request, argument layout,
failure policy and plan at each position. The interpreter checks the
whole batch against the initial caller stack. If any check fails it
returns no batch. Otherwise every sufficiently large interpreter depth
yields the same trace and final store. `batch_publication` associates
each Acceptance with the input at its index. `batch_refuses_countermodel`
rules out a normal acceptance at that position in the presence of
a compatible countermodel. These are models for repeated calls.
They add no batch interface to the native checker.

`input_motive` derives a bound for the recursive guard from the
second argument at the time of the call. The count follows the
structure of the proposition object. It never follows a pointer
stored in that object. The bound suffices at every binder and
implication. `ordered_natural_fact` constructs the comparison by
calling the selected predicate. Both this comparison and the direct
predicate in the bounded induction step use the traversal selection
when constructing a premise. The checker uses its branch selection
when constructing the two conditional implications or extracting a
motive. `branch_inventory` counts seven of the 37 sites in these bodies,
four in the checker and three in the predicate. The two constructions
in the recursive guard name one operand and move the other, so
`permuted_return` covers them. The other 20 sites covered from function
entry and the ten indexed sites still use interpreter order in the
public proof.

`selected_float_row` applies the selection in the dispatcher and
both floating builders. `NativeKernelTableDomain.v` also handles
type lists that cannot be decoded. `table_publication` starts at
`check` with integer or floating evidence, with the corresponding
table calls replaced in the outer checker frame. It establishes
caller preservation and the public verdict conditions on return,
and caller preservation with a storage failure on unwind. This
execution retains the interpreter order inside the twenty helpers.

Three recursive calls to `check_under` construct a proposition while
evaluating their arguments. They use `induction_base`, `induction_step`
and `existential_premise`. The construction can allocate or fail during
substitution. `NativeCxxOperandProducts.v` proves that each argument is
safe to evaluate first and at any later counter in the same store. Only
then does `feed` combine the values that the evaluations can return.
This keeps a throw in one argument from concealing an undefined operation
in another. `every_selection` realizes each permutation by selecting
positions, including when two arguments have identical expressions.

`original_guard` in `NativeKernelGuardSelection.v` recovers the captured
`check_under` body by definitional equality. `reordered_guard` lets the
incoming store and counter select a permutation for each unsequenced
seven-argument call in that body. Deeper frames use the interpreter.
`premise_orders` proves the checker postcondition under these choices
for induction and existential elimination. `ordered_publication` starts
at the public `check` with either form of evidence. A return preserves
the caller's objects and either refuses the evidence or publishes the
original goal with its revision and a proof of `sound_goal`. A propagated
exception is a storage failure and also preserves the caller's objects.

`NativeKernelRecursiveFrame.v` also abstracts the direct calls back to
`check_under`. Substituting the interpreter at those sites recovers the
selected body by conversion (`original_children`). The resolved program
has one such call from `check` and 23 from `check_under` itself. Each
recursive frame can select an argument order from the incoming state.
The selection leaves the positions of the results unchanged.

`every_frame` proves the checker postcondition for all 19 evidence forms
by induction on the available height. Running out of frames cannot
establish a postcondition (`no_frame`). The evidence size supplies a
sufficient height in `recursive_publication`, independently of the
configured depth limit. The theorem starts at the public entry for any
callable input. It covers rejection, sound publication and storage
exceptions, preserves the caller and rules out publication of falsity
when the context has a model. It does not assert that every order makes
the same allocation requests or returns the same rejection.

`nested_publication` proves the same postcondition with a second
selection for arithmetic. `frame_calls` abstracts both table calls
alongside the recursive invocation. `recover_frame` restores the
original table functions by conversion. Seventeen evidence forms
establish their frame postcondition for arbitrary table targets.
The integer and floating cases use `nested_int_call` and
`nested_float_call`, including the branches for undecodable inputs.
`every_nested_frame` composes all nineteen cases by induction.

The selection reaches the three builders, the floating dispatcher
and twenty helpers through calls that can include three further
functions, `all2`, `all3` and `fin` in `float_facts.cpp`.
`all_routes` checks the twenty-three distinct helper identifiers.
`local_dispatch` proves that a nested call selects the same body as
the builders. Omitting a selected target from a caller's list gives
`undefined`. For the ten terminal helpers, substituting that failing
dispatch leaves the captured computation unchanged by conversion.

`routed_publication` adds a third choice of argument order for
substitution and the constructors of recursive premises.
`routed_calls` extracts the two proposition overloads and the three
constructors from the checker frame. `recover_open_frame` restores the
original dispatch. `premise_source` and `walk_source` recover the
captured bodies of the constructors and the four traversals.
The selection applies inside these functions at each recursive call.
Braced initializers keep their specified order.

`walk_entry` accepts explicit triples and supplies the default index
for two arguments. `default_index` checks the default against the
captured declaration of each overload. The recursive engine only
accepts explicit triples. `literal_zero` and `literal_one` check the
conversions used when constructing premises.

The recursion bound comes from the objects supplied by the caller.
`argument_nodes` inspects a value or its place in the incoming heap.
`term_nodes` and `proposition_nodes` show that the encoding covers
every visited node. Including the replacement term leaves enough
height to shift it under binders. Exhausting the height gives no
outcome and cannot discharge a total correctness obligation. On
return, each overload produces the encoded result of checked
substitution. A substitution overflow requires failure of that
checked operation. Storage exceptions are accounted for separately.

`combined_publication` groups argument evaluation and parameter
initialization at the two public guards. `guard_arguments` reads
the argument expressions from the resolved body of `check`. The
reference expressions name places. The final expression supplies
the depth literal, which is converted to the unsigned parameter
type and stored in a fresh cell. A selected permutation can create
this cell before, between or after reference bindings. The
continuation releases it on return or unwind.

`validation_initializers` and `evidence_initializers` identify the
resulting operations with the slots of the two guard signatures.
`guard_source` recovers the binding prefix of the recursive evidence
checker with its three selections intact. `wp_initializers` transfers
total correctness through each chosen order. The two guards choose
their orders independently. `published_initializers` separately
replays a publication at its original places and allocation counters.

The buffer relation in `NativeKernelFrameBufferSteps.v` pairs a concrete
allocation and its live elements with a checker vector and a capacity bound.
The empty, size, reserve, push by copy or move, pop and clear proofs relate
the captured methods to the corresponding checker operations. For allocating
steps the checker uses the decisions observed by that step. The relation
preserves both stores on failure, and the exception kind with one difference
(`same_allocation`). For a count beyond the library's `max_size()` and within
the buffer's own limit the buffer asks its allocator for more bytes than any
object can have, so that `std::bad_alloc` leaves the source, where the
checker's sequence refuses the length with `std::bad_array_new_length`. An
excessive array length can carry different diagnostic details in the two
interpreters. For each push, `push_step_indexed` places both allocator
decisions within the source call. If growth requires storage, the array
request strictly precedes construction of the new element. A copy needing
storage consumes its own counter even if it throws. A move consumes no copy
counter. These bounds also hold on the exceptional path that releases the
fresh array.

`NativeKernelFrameBufferAlias.v` executes the subscript and copy in
`buffer.push_back(buffer[i])` on both sides. A successful push invalidates
the old checker reference by advancing the generation. The original source
slot still reads the same element if the push fits. On growth the slot
disappears with the old array. A failed push preserves both references.
`indexed_copy_pop` runs the following pop under the same allocation view.
It restores the original elements and retains the capacity reached by the
push. `singleton_copy` constructs both heaps for a full buffer and for one
with room, under either allocator policy of `example_platform`.

`NativeKernelFrameBufferHistory.v` composes any finite sequence of
`reserve` calls on one represented buffer. Each allocation uses a source
counter within its call. The counters increase strictly even across calls
that need no allocation. One checker schedule reproduces the spare capacity
and allocator decisions throughout the sequence. Success keeps the elements
and the maximum capacity requested or already held. On a throw the failing
request contributes no capacity change and no later request runs.
`reserve_from_empty` constructs the initial stores and the replay schedule.

`NativeKernelFrameBufferEdits.v` and `NativeKernelFrameBufferSequence.v`
extend this to mixed histories of reservation, pop from a nonempty buffer,
clear and `push_back(buffer[i])`. Each push evaluates the subscript again.
The element must be in range and cannot be moved from. Pop and clear keep
both capacity and allocator counters. `NativeKernelFrameBufferCopy.v`
uses the source library policy for the element copy, including all its
nested requests. On failure the two stores represent the completed prefix
and the exceptions are related by `same_allocation`. In
`rollback_after_growth` the array allocation succeeds but copying a string
throws. Both old references still read the original string.

`shared_history` in `NativeKernelFrameBufferShared.v` interleaves these
operations on any number of represented buffers, including buffers of
different element types. The receivers share a source heap and a checker
heap. Each side uses a single allocator schedule. The proof checks that
the other arrays remain separate when one grows and preserves checker
cells outside the set of receivers.

`mixed_history` combines these buffer operations with batches of
erasures in one table using keys borrowed from a second table.
The source heap contains the buffers, their arrays, the two owners
and their nodes. The checker heap holds the corresponding vectors and
maps. `separate_kinds` derives separation of the two kinds of source
storage from their live cell contents. `separate_models` establishes
the analogous result for checker cells. These lemmas let the proof
restore the table representations after a buffer edit and the buffer
representations after an erasure.

`container_replay` constructs one schedule for the executed operations.
The receiver's generation increases by the number of removed rows.
The lender keeps its tree, generation and key references. If an edit
throws, `fault_at` identifies the same operation on both heaps and
records matching replies for the whole earlier prefix. The exceptional
state still represents the buffers and tables at that prefix.
`erase_grow_erase` and `erase_then_denied` exercise the two outcomes
of a reservation between erasures of the same borrowed key.

`NativeKernelFrameBufferContext.v` constructs separate arrays for the
binders and premises of a checker state whose elements fit in storage.
`stacks_then_check` reestablishes the input conditions for the captured
`check_under` after a successful history ending in the given contexts.
The schedule uses the original allocator policy after the history.
`pop_then_check` removes the innermost premise and binder. In
`retired_hypothesis`, hypothesis zero can no longer prove falsity after
both scopes close. The proof covers the stack operations preceding that
call. Inside the call the checker still uses vector primitives.

`NativeKernelFrameBufferExternal.v` covers a push from a live lvalue
without a preceding subscript. If the receiver has a free slot, the copy
can start immediately. `NativeKernelFrameBufferBinder.v` reads the binder
field of a universal proposition and preserves the boxed body across
relocation. For matching universal introduction evidence,
`enter_universal` in `NativeKernelFrameBufferUniversal.v` follows the push
with the captured recursive call on the two bodies. It starts with the
two stacks at their current lengths and checks the successor depth even
when the parent is at the configured limit.

`published_stacks` in `NativeKernelFrameBufferPasses.v` starts with a
completed publication by the captured `check`. The depth guard, validation
result and checked evidence come from `check_replayable`. The function
`peel` selects consecutive universal goals whose evidence introduces the
same supported types, stopping at the first mismatch or the depth bound.
The inner evidence checks under exactly those binders. The outer goal
holds in every model of the caller's context.

The replay of this prefix starts with two empty buffers. Each binder
comes from a subobject of the original goal. At each push the proof
records the source allocation window, including any requests from
copying the binder. A failed push stops the traversal at that binder.
A normal return from validation pops the binders in reverse order.
On successful validation, `clear` retains the array and the checker
advances the generation of its empty locals vector. The evidence pass
then starts with capacity equal to the number of binders traversed.
It reads the original goal and proof and restores the caller's context
after a normal return, including a rejection.

`published_history` in `NativeKernelFrameBufferJoined.v` joins the
two sequences of pushes. At the counter returned by `clear` it extends
the schedule with the evidence pass, preserving every earlier entry.
The extended schedule replays the validation pushes to the same store
and counter. `retained_slots` proves that every push in the second
sequence has room, including a push whose element copy throws.

`published_policy` runs the intervening validator on the same schedule
as both sequences. An operand trial may inspect a future allocation
decision. The proof uses `allocator_returns` to show that, with the same
choice of operand orders and trials, two normal returns agree on the
result, store and counter. Total correctness accounts for the other
possibility, a storage failure that stops the replay before the next
phase. The checker functions that run at this level propagate storage
failures.
A handler that recovered from one could change the result.

`published_execution` in `NativeKernelPublicExecution.v` recovers the
four parameter bindings, the calls to `validate_proposition` and
`check_under`, and the construction of the published Acceptance.
Each borrowed argument keeps its root, generation and path. A value
parameter bound by reference occupies a fresh cell. The two calls use
the same locals cell. Its generation advances on `clear`, and the
premises cell comes into existence only after validation.

`published_capacity` derives a bound in bytes from the successful
appends in that validation. `binder_peak` counts both kinds of
quantifier and takes the maximum of the two branches of each binary
connective. The source array reconstructed at the entry to
`check_under` has that many slots. The proof relates it to the original
checker frame and replays the matching universal introductions without
growth, including a possible failure while copying an element.

`published_buffers` in `NativeKernelBinderPublication.v` uses the full
sequence of binder operations derived from the formula. Each push
copies a binder from a path in the boxed goal. Nested quantifiers
require distinct slots. Siblings can reuse a slot after a pop.
`closed_bounds` proves that a traversal starting empty ends empty
with exactly `binder_peak` slots. The captured methods run on one
heap, through the first exception or through the final pop and
`clear` into the matching evidence prefix. The replay records the
allocation decisions for both array growth and element copies.

`published_schedule` in `NativeKernelPublicSchedule.v` derives the
stack generation and allocator intervals from the successful
`validate_proposition` call. Each completed scope advances the
generation twice. The number of edits therefore determines the
generation seen by `clear`, even when sibling scopes reuse space.
The interpreted push consumes a counter for its capacity check and
may consume a second counter for a copy that owns storage.

`published_intervals` in `NativeKernelPublicIntervals.v` also follows
the matching universal introductions in `check_under`. A parameter
cell consumes a counter before each push. The proof places the source
allocation decisions in disjoint intervals within the two calls. It
preserves the original allocator's answer to every request outside
the selected slots. A failed reservation can leave a copy slot unused.
The same policy applies to the two stack projections, the public
entry and separate reruns of each guard on the original arguments.
When an edit fails, the projection stops at that edit and retains
the completed prefix.

`matching_views` in `NativeKernelFrameBufferViews.v` compares the
captured conversion to `std::span` with conversion of the checker
vector. For each index in the live prefix, a subscript returns the
same place as iteration on that heap. Both loads yield the same
element. The length excludes spare slots. A generation change in the
checker or retirement of the source array invalidates the old range.

`published_facts` in `NativeKernelFactPublication.v` applies when the
published evidence starts with a linear arithmetic node or reaches one
through matching universal introductions. The proof recovers the
context, the checked evidence of every fact and the element bounds.
On fresh heaps, `gather_facts` executes the reservation and the range
loop's copies of `fact.proposition`. The operand of each push is a
member of the original evidence object. The first failing operation
matches under one allocator schedule, including failure of a nested
copy after a successful reservation. The destructor preserves the
evidence object on both exits.

On success, `live_consumers` passes each view to the captured
`arithmetic_system` and, on successful translation, uses the original
certificate in `refutes`. A successful refutation implies the model's
linear judgment on the same facts. An unallocated empty buffer converts
to a null span. Its `PNull` marker cannot be read or assigned. Both
passes visit zero elements even if the heap has no cell zero. A span
over an array still checks the backing cell and generation at length
zero. `NativeKernelViewCases.v` covers both cases. The proof of
`arithmetic_system_ranges` handles this case separately and retains
`arithmetic_system_holds` for the vector-backed interface.

`published_exits` additionally runs the captured destructor and
removes the automatic object's cell. `exact_layout` accounts for
the entire source heap during collection. The initial reservation
creates at most one backing array, and subsequent pushes fit in
that space. On normal return, rejection or unwinding, the final
heap contains exactly the original proof cell. `pair_scope_unwind`
checks this result when a nested argument vector needs storage
during the second copy.

`linear_root_sound` in `NativeKernelFactSoundness.v` starts with
a callable input whose proof is a linear arithmetic node. The
goal and proof can both be malformed. The theorem derives the
representation bounds from the input. The projection checks the
depth limit, calls the captured validator on the native goal and
reads the fact count from the proof before reserving storage.

`run_verified_rows` keeps the same two context stacks for the
whole range. Each iteration calls `validate_proposition`, inspects
the proposition node for equality, follows `Box::operator*` to the
evidence and calls `check_under`. Only then does it copy the
proposition from the proof. A failed check leaves the earlier
prefix in the buffer. A throwing check can also disturb the two
stacks. Removing the stack cells exposes the original proof and
the buffer with exactly the completed prefix.

On completion the captured span conversion supplies
`arithmetic_system` and the certificate comes from the same
proof object. A true decision implies model acceptance and truth
in every model of the caller's context. Success, rejection and
exceptions all leave just the input proof on this heap.
`NativeKernelFactComparisons.v` compares the projection and
the captured public entry on nine concrete inputs, including a
second fact with an unavailable hypothesis and a zero fact limit.

`linear_public_sound` starts instead at the four arguments of any
callable linear root. It uses the original heap, counter and argument
bindings. A reference can point into an existing object. A temporary
occupies a new cell for the duration of its binding. The projected
entry validates the goal, releases the validation result, clears the
locals and creates the assumptions stack. The projection uses the
checker representation for these stacks and runs the captured
`FrameBuffer<Proposition>` methods for the facts.

`caller_rows` reads each proposition and boxed proof from the caller's
vector. It preserves the checked prefix through recursive calls that
can change both stack generations. `run_scoped_rows` destroys the array
and releases the header on success, refusal and exceptional exits. The
destructor preserves the counter. Binding cleanup restores the caller's
heap, including on an allocation failure. A true decision implies
model acceptance and semantic truth without assuming a publication.

For a published linear proof, `published_linear_policies` identifies
the exact state at entry to the captured `check_under`. It includes
the counter and generations after validation and clearing the locals.
Every rescheduling of storage that returns from the public call
reaches those same argument places and that same state. The proof
relates the outcome of the projection to its own execution from
there. The two executions may still make different storage requests
inside the branch. `NativeKernelCallerCases.v` compares concrete runs
with gaps in the heap, nonzero generations, a goal borrowed from the
proof and both accepting and refusing certificates.

The projections allow time to advance between edits. They do not
reconstruct the intervening control flow of the whole heap interpreter.
The first exception in a projection still needs to be related to the
first exception in the complete run, which can occur in another call.

The heap interpreter runs range loops over element places. A loop reference
denotes that element, while a value binding owns its local copy. When a table
node constructs a key and the mapped constructor throws, unwinding destroys
the key. `NativeKernelOrderedTableStorage.v` establishes `key_ready` for the
two kernel key types, a 32-bit unsigned index and a typed term. Each node
owns storage for the row, the two child owners, a parent pointer and a
height. Placing these members in disjoint allocation blocks bounds the row
count below 2^62 and excludes sharing a node between two owning tables.
The source-level specifications for insertion, erasure and copy assignment
use those results.

`NativeKernelOrderedTableSteps.v` relates an owning table and a checker
map in separate cells. The in-order list assigns a row number to each
node. The null iterator has exactly one number, the length of the list.
Lookup, begin, end, comparison and dereference use this numbering.
`NativeKernelOrderedTableHistory.v` composes calls to `erase(key)` with a
single placement of the surviving nodes. Each successful erasure advances
the map generation once and invalidates old row places. A miss changes
neither store. The checker returns a count of zero or one and the source
returns a Boolean. The proof records both results. The call in `linear_builder.hpp`
discards the result.

`NativeKernelOrderedTableBorrow.v` covers the erasures in a traversal of
another table. `borrowed_keys` pairs the place of each row's first member
with its key. `paired_tables` places both owners' nodes together in
disjoint storage. For any selection of those keys, including repeats,
`erase_borrowed` preserves the donor, every key reference and the joint
placement of surviving nodes. It relates each Boolean to its count and
counts the rows removed.

The subtraction loop in `linear_builder.hpp` first takes a reference to
`result.terms[variable]`. On a normal return from the captured
`operator[]`, `subscript_step` follows the checker lookup of the
same key. If both return, the mapped member in the tree and the
checker reference read the same value at the same in-order index.
A hit keeps the original map. An insertion gives the new row its
value-initialized element and advances the generation. The proof
tracks the row request at the original checker counter. A refusal
leaves the checker map unchanged. On a source exception the original
table heap is intact.

`subscript_borrowed` derives the separation of the key from the
receiver's writes using both tables. Any new node is beyond the
donor's original cells. The donor still represents its own map
after a hit, a successful insertion or a checker allocation failure.

`NativeKernelSubscriptReplay.v` uses the successful request captured by
`insert_leaf` before the node constructor. `node_view_request` compares
the source object request to the checker row request at its own counter,
including the allocation size and alignment. `borrowed_replay` constructs
this replay from a normal return and preserves the donor. A hit makes
no row request.

`NativeKernelSubscriptWrite.v` proves that storing through the returned
places replaces exactly the selected mapped value. The in-order cells,
keys, AVL balance and checker generation survive. `subscript_placement`
in `NativeKernelSubscriptPlacement.v` extends the address map given a new
block of sufficient extent disjoint from the live nodes. `paired_write`
preserves this joint representation. `paired_subtract` uses the captured
`subtract_wide` at both references, including the converted value written
on overflow. `erase_zero` removes the zero row by borrowed key and makes
the old checker references stale.

`copy_then_subtract` runs the captured table copy constructor. Failure
leaves the input heap unchanged. On success, the new cell numbers
select proposed blocks for the copy. `copy_space_complete` accepts
every aligned joint placement of the requested sizes with the donor.
For each subsequent miss, `grant_iff` characterizes a grant by the
platform decision, the extent of the Node members, alignment and
disjointness from both live tables. A hit makes no request. The address
proposals are separate inputs because the platform reports refusals
without giving an address.

`subtract_composed` starts with these two represented tables. It derives
their order, reads the donor and old coefficient, follows the captured
successor and uses one replay policy for the checker's row requests.
`subtract_exits` includes the final constant subtraction. On overflow
or allocation failure the local table is destroyed and the donor
survives. Each coefficient occurs at most once in the donor, so a later
row cannot repair an overflow. On success of the captured Builder method
the traversal agrees unless its own allocator failed. The resulting
expression denotes the difference under every valuation.

`captured_errors` checks both return literals and the resolved `fail`
target. In `copy_then_report` the first coefficient overflow takes
precedence over the constant check. On either overflow the diagnostic
string request runs before cleanup. If it succeeds the captured call
returns the corresponding core error. If it fails the local table is
destroyed on unwind. `subtract_reported` uses one allocator policy for
the checker row requests and that string. `exit_frame` preserves the
original answers outside those operations.

`copy_automatic` uses the cells returned by the copy constructor.
`packing_exact` proves that choosing the earliest aligned gap for
each equally sized node succeeds exactly when a placement exists.
The search considers zero and the aligned ends of existing blocks.
If the constructor returns but no placement exists, the proof rules
out a physical layout under those reservations. It does not infer a
constructor exception from that discrepancy.

`managed_rows` computes the next address from the live tables at each
iteration. `charged_steps` checks each grant against both tables and
the supplied reservations. `last_refusal` separates platform refusal
from exhaustion of the available gaps.

`subtract_image` takes an image with both expression values among its
owners. The values may coincide. `expression_image` obtains the index,
coefficient and constant ranges from the bytes and locates the donor
blocks by counting the storage needs of preceding owners. Every other
block stays reserved. `donor_resident` checks node size and alignment
and maps the in-order cells to those blocks. `packing_permutation`
shows that putting the donor first preserves the complete list of
addresses selected for the copy. A single-node search preserves the
grant decision and can select a different address. The proof still
requires represented source trees, matching rows and a checker map.
Deriving a complete image and its link to each live object from the
enclosing call and relating the allocator history to the host remain open.

`observed_subtraction` starts with caller history, two live expression
reads and a storage image. It derives the local checker map from the
donor rows. Every completed interpreter depth agrees on the result.
Returning or unwinding preserves the caller store. An exception has a
failed storage request in the platform model. On success the expression
evaluates to the difference for every valuation. `difference_decision`
characterizes the final coefficient and constant bounds when the
traversal has no allocation failure.

`placed_subtraction` checks the aligned space after the last block
using the original row count. With enough space and checked donor
nodes, a successful copy has a layout. Its two post-copy traversals
agree on the rows or stop at the same refused request. The captured
method and the replay may still differ on allocation. Failure of the
suffix check leaves open the possibility of using gaps. If the total
occupied bytes plus the new nodes exceed the address space,
`capacity_exhausted` rules out even a fragmented placement.

`scan_operands` checks the initialized roots of both arguments, their
scalar bytes and allocated blocks. Two references to the same cell
share a single image after both generation checks. Equal expressions
in different cells require separate storage. The scan rejects moves
and requires strictly increasing row keys. It accepts subobjects
selected by valid paths. Given a live caller stack, `retries_safe`
preserves these checks and the caller memory through every finite
sequence of completed calls, including allocation exceptions.

For whole expressions, `check_inputs` also checks the stack, reads
both source tables and checks the donor node layout. `follow_tree`
follows owning links with a budget from the observed row count. The
right subtree gets the budget left by the left subtree. The reader
checks parent links, exact field types, AVL balance and heights,
unique ownership and equality of the in-order rows with the decoded
expression. Separate tables cannot share a descendant. A shared
argument requires one table address and one tree.

`checked_execution` derives the captured result and preserves the
input check. On a successful return, `checked_replay` compares the
result with the copy and subtraction model using the recovered
trees. `replay_at_call` does this at the caller clock of any successful
retry. Each comparison starts from the same source heap snapshot.
`consistent_successes` proves equal payloads across two modeled
platforms for the same argument values and caller memory.

When both arguments are references to whole expressions, `check_stack`
uses the supplied stack in cell order. `stack_frame` keeps the
reservations of every cell except the donor in the replay. The donor
keeps its own blocks. `stack_replay` plans the copy against the full
image, including unrelated objects on either side of the arguments.
`copy_avoids_cell` proves disjointness with the blocks of any cell
found in that stack. If the blocks of one cell alone exhaust the
available space, `cell_exhausted` rules out a plan for the whole stack.
The image must cover all the supplied cells and pass the byte checks.

`check_nested` also handles references to expressions inside these
cells. The check validates each generation and path, then compares
root and path to distinguish aliases from siblings. It checks row
order, tree ownership and donor node capacity. `section_borrowed`
locates the two sequences of scalar observations and allocations
in the whole image. `row_intervals` proves that different expressions
occupy disjoint intervals, even when they have identical rows.
`reserved_left` puts all original left rows in the surrounding
reservation when the operands are distinct. `interior_grant` checks
each allocation against those rows as subtraction modifies a copy.
`nested_execution` rechecks the observations after an exception or
a return. `nested_replay_at` uses the actual entry clock of a
successful attempt, including a retry after an earlier failure.
All proofs start with the supplied stack and temporary objects.
`guarded_replay` uses the full input allocation list for each grant,
including an aliased donor. When the live donor occupies exactly its
original blocks, `nested_grant` shows that checking those blocks again
preserves the grant decision. The selected address may change.

`NativeKernelOrderedTableBuilder.v` derives lookup for `variables_`,
`values_` and `divisions_` from the Builder state. The tree comparison
uses the finite set of row keys and the query, with equality checked on
the encoded width, signedness and term. `typed_position` runs the captured
`TypedTermOrder::operator()` in the checker's map search. It preserves
the caller's store and allows the allocation counter to advance, including
on an allocation exception. On success the iterator addresses the same
row as the tree search, or the end on a miss. `builder_lookups_at` uses
the actual member paths in the checker. The tree side requires a live
balanced receiver with the same rows.

`builder_storage_at` derives the three map views from a single
represented Builder and a checked image. `row_partition` separates
node allocations from those owned by keys and mapped objects.
The count of earlier rows alone does not determine the position of
a node in the original allocation list. `row_index` counts the
storage of each earlier key and value too. `builder_storage_search`
connects the lookup position to the exact block on a hit and to the
end iterator on a miss. This requires enough space for the source
node members. For distinct keys in `values_`, `builder_operands`
recovers separate row intervals even if the cached expressions are
equal. `cached_subtraction` uses these fields as operands under the
checked capacity and tree conditions.

For a map field directly inside a live object, `member_image` splits
the actual owner image at that field. `row_image_cut` counts both
integer fields and allocations, including the contents of keys and
values. `insertion_clearance` checks a new row against all live blocks.
`replacement_clearance` permits reuse of blocks removed with the old
row. The inverse operations recover the original bytes and allocation
order. Restoring those bytes does not revive expired iterators.

`seek_row_exhausted` accounts for the alignment of the source node
and of the modeled entry using their least common multiple. The search
checks zero and the ends of live blocks, rounded up to this alignment.
`row_grant_refusal` characterizes failure for the supplied child image
and live blocks. This address check is separate from the machine's
`serve` decision for a row request.

`member_emplace` follows a successful comparison and construction
through the request, structural write, refreshed iterator and row image.
The lookup and image premises apply to the heap at the point of the
write. `member_subscript_insert` follows the reference to the second
member of the pair. `member_iterator_erase` proves that using the same
iterator again gives `Undefined` in the machine. Excluding that use on
every reachable path and maintaining the balanced source tree and
allocation history across all checker calls remain open.

`row_capacity_exact` proves that choosing the lowest legal address
at each step succeeds precisely when the requested number of nodes
of one type fits around the live blocks. It uses both alignment
requirements. The child blocks have already been chosen and may have
different sizes. `copy_checked` recovers the node list, the child
blocks in visitation order and the original integer bytes.
`borrowed_copy_entry` reserves the entire caller image and preserves
prior references when the local copy enters scope.

`successful_needs` relates the machine's ordered copy demands to
the storage descriptors for any value with `CopyOk`. The library can
ask for more storage than the minimum representation requires.
`built_requests` reduces the remaining capacity checks to the child
blocks. For a covered image, `rejection_exact` identifies the first
refused request, the corresponding block and the allocator index.
`typed_copy_entry` connects these results to a by-value declaration
of a nonempty map. An empty map skips the request. Binding a live map
by reference skips both the copy and the local cell. Releasing a local
on return or exception requires the continuation to leave that cell
at the head of the heap.

For map rows whose fields own no additional blocks, `row_only_capacity`
tests whether a copy fits beside all allocations in the caller image.
`row_only_declare` constructs a candidate and separates that capacity
test from the platform decision. Under a checked copy plan,
`failed_node_exact` identifies the unique request index and proposed
block for a storage exception. No object is installed on refusal.

`consultations` records the request index, size and alignment at each
actual policy query. It skips inline storage and stops before calling
the allocator on an invalid length. `obtain_trace_exact` proves that
replacing the refusal policy preserves the trace and the interpreter
outcome exactly when it preserves the answers to these queries.
The proof includes moves, expired references and empty boxes.
`same_exit_different_trace` and `same_trace_different_exit` show why
both observations matter. In the 16-byte key example the node request
is 80 bytes in a 128-byte candidate block. Only the libstdc++ model
asks for another 33 bytes.

`NativeKernelOrderedTableTraversal.v` follows both comparison directions
in the captured `find` loop and removes its local cursor on unwinding.
`compared_builder` runs the captured comparator on both sides. The trees
and maps may compare different keys on the way to the same answer.
On normal return, the common row number selects the variable, expression
or division membership given by `find_var`, `find_value` or `mem_div`.
The expression relation uses coefficients. Each search can independently
encounter a storage exception and both preserve their caller's memory.

`tools/formal/audit/obligations.tsv` records each link as an obligation.
`NativeKernelCheckRefinement.v` supplies the proof of `check_holds` to
the four results of `NativeKernelSoundness.v`. The registry checks the
resulting refinement, termination, soundness and consistency theorems
against the independent statements in `NativeObligations.v`. The full audit
also checks their assumptions. Agreement of the semantics with ISO C++
is tested empirically
([NATIVE_VALIDATION.md](../tools/formal/NATIVE_VALIDATION.md)), and stays in the
trusted computing base.

The recurring gate is `make ci-native-kernel` (`verify_native_kernel.sh`:
source, semantics and obligations gates with their mutation tests); the full
model audit is `tools/formal/check.sh`. Neither claims completion. The
completion gate is `tools/formal/verify_native_obligations.sh --complete`, which
fails while any obligation is open. Native refinement stays `PARTIAL` until it
passes on the release commit. The workflow is described in
[REFINEMENT.md](../tools/formal/REFINEMENT.md#native-m7-gate-remains-separate).

#### Mathematical acceptance and resource bounds

`NativeArithmeticCertificate.v`, `BoundedKernel.v`, `NativeRuleControl.v`,
`NativeControlExecution.v` and `KernelFuel.v` compose the bounded arithmetic
certificate decision with the existing typing, normalization, translation and
nineteen proof rules. `native_check_certificate_refines` relates a successful
forward accumulation to the original `Certificate.check_certificate`, with
exact coefficient and constant sums under the checked Wide range.
`native_control_refines_to` and `bounded_control_exact_at` target the existing
exact checker; the default-fuel equality targets `Linear.kernel_check`.
`Linear.v` factors the certificate decision and translation recursion depth
without changing the original `lin_ok` interface.

Native depth is configurable, so the fixed reference fuel 512 is not a
universal upper bound on successful native normalization. `KernelFuel.v`
provides `kernel_check_at` and its mathematical soundness endpoint. The
normalizer internal to the linear translator still uses fixed `nf`, distinct
from its translation recursion fuel. A full native correspondence must
account for both. The 513-definition chain in the budget regression exposes
this distinction. Fuel exhaustion is not a native rejection or timeout.

`NativeBudget.v` models checked normalization charges, sequential charging
and representable successors. Production guards check additions before
charging, refuse the maximum uint32 depth limit where recursion would wrap,
and prevent a terminal operation from charging past the budget. The default
limits are unchanged. Certificate node and depth guards likewise precede
incrementing. Successful resource guards are arithmetic contracts, not
proofs that every native call observes them.

#### Types, integer and floating-point operations

`NativeTypeAdmission.v` retains malformed raw tags, signatures, extents and
indexed-vector arities. Its recursive traversal shares the 4096-node budget
across siblings; root depth zero allows depth 64. Abstract identities are
nonempty byte strings of at most 4096 bytes; observation vectors have at
most 256 members. A successful decode targets `ty_ok` and has an exact
re-encoding and node-count contract. This representation does not admit
arbitrary invalid or moved-from C++ objects.

`NativeIntegerRefinement.v` covers scalar type admission, representability,
range bounds, mask/wrap operations and unsigned magnitude. The scalar
interpreter in `NativeSourceFragment.v` covers supported field reads,
constant comparisons, short-circuit logic, acyclic predicate calls, early
returns and reviewed shift/cast/bitwise forms. Its exact source forms cover
`is_supported_width`, `is_machine`, `is_unbounded`, scalar `is_supported`,
`minimum_value`, `maximum_value`, `is_representable`, `wrap_into` and
`magnitude`.

`RestoringDivision.v` uses the prefix invariant `prefix = q*d+r`, with
`0 <= r < d`. `NativeDivisionMachine.v` interprets the positional quotient
writes in `divide_magnitudes`, including the 64-bit fast path, bit alignment
for OR, remainder shifts and the 128-bit register bounds. Its signed-wrapper
semantics use complement-plus-one and two's-complement signed reconstruction.
The candidate universal results apply to nonzero divisors and representable
signed truncating quotients; neither division by zero nor the signed minimum
quotient by -1 is claimed defined or exact. The two's-complement 128-bit word
interpretation and actual compiler operations remain correspondence obligations.

`NativeFloatBits.v` models guarded bit shifts, low bits, round-to-nearest-even
and `round_cell` against `FloatCell.v`, distinguishing resource refusal from
IEEE overflow. `NativeFloatExecution.v` and `NativePrimitiveExecution.v`
cover guarded finite arithmetic, special values, comparison, classification
and conversions via the existing float model. These leaf contracts do not
by themselves establish all machine-level computations, including native
`bit_width` and the representation of every canonical encoding. The
production float typer and normalizer explicitly reject unknown FloatOp
tags, whose arity would otherwise be zero.

`NativeFactRows.v` enumerates 1,560 integer configurations (twelve rows at
both signednesses and widths 0 through 64) and 898 float configurations
(59 rows in both formats and the conversion combinations at rows 15/16/50,
both signednesses and widths 0 through 64). The captured list includes
expected refusals, including row 11 for the signed one-bit type.
`capture_native_fact_rows.cpp` obtains full proposition trees from the
native functions. The generated Gallina equality checks
link these trees to `int_row_sound` and `float_row_sound`. This is finite
validation, not a proof of arbitrary malformed native inputs or fact-rule
execution.

#### Typing, contexts and substitution

`NativeTypingExecution.v` independently models all eight term variants,
17 integer and 16 float primitives, supported types, recursive depth,
argument order and reverse binder indexing. Successful results refine
`Typing.type_of`; the model does not reproduce every rejection diagnostic
or failure ordering. The checker frames and recursive Builder conversion
reuse this traversal. Float canonicality remains a formal leaf contract.

`NativeContextAdmission.v` and `NativeBoundedContext.v` use the upstream
`replay_definition`, `replay_lookup`, `replay_sig`, `replay_body`,
`replay_def_ok` and `replay_admit`. They check duplicate IDs, all parameter
and result types, and body typing against the preceding definitions, at the
native default depth 512. The native vector is oldest-first and the replay
list newest-first; uniqueness of IDs makes their lookups agree. Dependencies
are ranked by insertion position, not numeric ID. The same admitted rows
supply both signatures and bodies; final defensive validation supplies the
existing logical context fields. The vector commit model preserves earlier
definitions on refusal or allocation failure and tracks reference invalidation
on reallocation. `NativeLookupSemantics.v` additionally parses the native
const-reference range-for: end test, stamped-reference read, comparison,
advance and pointer/null return. `lookup_returns` is a fuel-independent
relation with candidate totality, determinism and exact lookup theorems over
all represented vectors (not only unique IDs or sampled lengths).

`CheckedSubstitution.v` and `NativeSubstitutionExecution.v` model all four
`shift`/`instantiate` overloads for terms and propositions, binder cutoffs,
recursive argument traversal and checked unsigned index arithmetic.
`NativeRawSubstitution.v` retains raw argument vectors, including malformed
projection/element arities, and relates encoded and decoded term trees.
The production `substitution.cpp` throws `SubstitutionOverflow` on an
unrepresentable successor/addition; the public checker catches that marker
and refuses. Hypothesis distance is checked before narrowing to uint32.
Direct callers of the substitution functions must handle the exceptional
exit. An arbitrary invalid C++ object is outside this contract.

#### Normalization and ordered representation

`NativeNormalizerExecution.v` models definition-body substitution in
`context.cpp` separately from de Bruijn shifting/instantiation. Reverse
argument selection, recursive argument order, unfolding, depth and the shared
step counter are explicit. `NativePolynomialReader.v` threads the same
counter across nested monomial work and checked degree charges;
`NativePolynomialExecution.v` covers bounded coefficient, sum and product
operations. `NativePrimitiveExecution.v` composes the remaining integer and
float paths with these operations. The contracts refine successful modeled
normalization to the appropriate fuel-indexed mathematical normalizer.

`Normalize.v` aligns signedness order and type annotation comparisons in
projection, element and float primitive nodes with the native comparator.
`NativeTypeKey.v` parses the length-prefixed identity, decimal and nested
parts of its type key, including arbitrary byte identities. The associated
injectivity and ordering scripts in `NativeComparatorLaws.v` relate term,
typed-term and factor keys to ordered-map/set operations.
`NativeRawComparator.v` retains entire raw child vectors even for malformed
arities. `NativeMapOrder.v` provides canonical ordering of distinct numeric
coefficient keys, preserves extensional row/range evaluation and rejects
duplicate keys. Cache insertion order is not assumed to be ascending;
the ordered view is used when reading native map coefficients. Comparator
or normalizer changes can affect certificate variable numbering and require
rerunning the existing replay, normalization and translation corpora.

#### Linear Builder and certificate execution

`NativeBuilderArithmetic.v` relates checked scale, subtraction, row completion,
paired comparisons and interval accumulation to `Linear.eval_e` and
`Certificate.value` for arbitrary valuations. `NativeBuilderGrammar.v`
parses the five reviewed Builder helper methods and their declarations;
`NativeBuilderMachine.v` interprets initialization, iteration, checked
constant operations, return and range guards in order. The range contracts
require valid variable metadata; `NativeBuilderRegistration.v` derives the
metadata premise from the modeled `Linear.Good` invariant, not from an
assumption that all native execution maintains it. Registration models fresh
uint32 slots, stable previous indices, cache lookup and first-wins ranges.
Production Builder guards the narrowing casts and range subscripts.

`NativeBuilderRows.v` relates states with identical metadata and variable
allocation order and position-wise equivalent constraints/disjunctions.
`NativeAtomicBuilder.v`, `NativePolynomialBuilder.v`, `NativeFitsBuilder.v`,
`NativeBooleanBuilder.v`, `NativeDivisionRows.v` and `NativeRecursiveBuilder.v`
compose value/variable caching, factor registration, polynomial reads,
representability and Boolean comparisons, widening/narrowing and recursive
quotient/remainder construction. Division identity is registered before
recursive quotient/remainder construction to avoid re-entering the same
case. `NativeLinearSafety.v` covers checked signed Wide subtraction,
multiplication/negation and wrap hints; the production code refuses
unrepresentable arithmetic instead of first negating a signed minimum.
The checked-negation path may conservatively refuse a case whose combined
mathematical operation fits.

`NativeSystemTransport.v` transports acceptance between position-wise
extensionally equivalent systems with equal variable counts, including all
three certificate constructors. This permits map normalization of coefficient
lists but not arbitrary reordering of constraint positions. The
`builder_correspondence` interface must still be established for every
reachable native Builder state, not merely for the modeled recursive Builder.

`NativeMapCertificate.v`, `NativeCertificateLoops.v`,
`NativeCertificateExecution.v` and `NativeCertificateRunner.v` model the
multiplier loop, exact map accumulation, split-row construction, active
constraint push/pop, sibling recursion and common node budget. The checker
multiplies each coefficient first. Only a successful product reaches the
table lookup, which may insert a zero. The lookup finishes before the
checked addition takes the accumulator by reference. The checked
sum/refutation contracts target `Certificate.refutes` for FarkasSum,
IntegerSplit and DisjunctionCases. The source grammar in
`NativeCertificateSource.v` recognizes the complete reviewed Checker class,
public `refutes` wrapper and helper declarations. Its represented execution
is not an independent proof of the C++ standard library or actual Checker
object state.

#### Storage, control and publication

`NativeExecution.v` separates normal return, raised exception with
post-state, undefined behavior, termination and evaluator exhaustion. Its
finite loop relation and scope cleanup model execution, including unwinding.
`NativeOwnedStorage.v`, `NativeBoxSource.v` and `NativeContainers.v` cover
fresh logical owning cells, exclusive Box ownership, deep copy, move,
vector capacity and epoch-stamped references, ordered map/set nodes,
variant active tags and expected access. Null/dead dereference is undefined;
undefined behavior cannot be treated as a normal refusal or caught exception.

`NativeRecursiveValue.v`, `NativeLayoutSource.v`,
`NativeRecursiveLifetime.v` and `NativeLayoutInjectivity.v` instantiate
abstract payload layouts for the four Type, eight Term, seven Proposition,
three certificate and nineteen ProofTerm variants. Candidate contracts cover
injectivity of the layouts, fresh/disjoint copied tokens, rollback of partial
copy allocation, preservation of a destination until a copy succeeds,
recursive destruction, independent roots and live reads. Pure shape
projection is distinct from live dereference. The tokens are logical
owning-cell identities, not actual C++ addresses or byte layout. These
models do not establish arbitrary STL exception guarantees.

`NativeStackExecution.v`, `NativeProofConstruction.v`,
`NativePredicateExecution.v` and `NativeCheckerFrames.v` model proof-premise
construction, binder/hypothesis order, all seven proposition-validation
constructors and all nineteen proof rules, temporary motives, the two
branches of case analysis, and restoration of binder/hypothesis values on
normal return. A sibling receives the updated physical vector state; its
logical stacks must not inherit temporary binders or hypotheses. Exceptions
are separate outcomes and do not imply that a manual pop ran. Public
validation clears locals before checking the proof.

Rule 15 is modeled for both of its binders. `checked_strip_nat_guard`
(`NativeNaturalInduction.v`) transcribes `strip_natural_guard` of `proof.cpp`
with its uint32 binder index, whose exhaustion refuses instead of wrapping, and
refines `strip_nat_guard` of `Checker.v`; on a goal whose leading binders fit the
index the two agree exactly (`checked_strip_nat_guard_in_range`).
`checked_motive` transcribes `induction_motive`, and `native_rule_accept` derives
the finite and the guarded natural case by separate rules; without the guard no
induction evidence derives a goal over `@Z` (`unguarded_induction_underivable`).
The source gate captures `natural_guard`, `strip_natural_guard`,
`induction_motive`, `induction_base` and `induction_step`, and its
`captured_induction_premises` states that the captured functions compute, for
every integer type, the motive and the two premises the modeled rule uses. The
keyed observations of section 5 are covered by the typing and normalization
fragments of `context.cpp`.

`NativeAcceptance.v` models the final copy of the exact checked proposition.
`owned_kernel_refines` and `owned_kernel_sound` connect successful live
publication to the mathematical checker and its soundness. The
`vector_admitted_owned_check` composition additionally binds the checker to
the same admitted definition rows. A failed copy does not publish an
Acceptance. The endpoint remains a theorem candidate about represented
execution; establishing it for every actual native execution is M7's
remaining implementation-level obligation. See [TRUST.md](TRUST.md#55-native-kernel-correspondence-m7)
for the assurance boundary, [CI.md](CI.md#native-kernel-refinement-checks-m7)
for the gates, and [STATUS.md](STATUS.md#native-kernel-refinement-m7) for
verification status.

---

## 18. Changing the core

A semantic change to the calculus — a type, term or proof former, a
primitive's meaning, a typing or well-formedness condition, substitution,
normalization, a rule, the arithmetic translation, certificate checking or a
limit's effect — changes the formal core. It needs:

- an update to this document in the same commit, and to `FOUNDATIONS.md`,
  `SPEC.md` and `TRUST.md` where they state the concept;
- new versions in `kernel/include/cppl/kernel/version.hpp`, which also bind
  verification interfaces (`TRUST.md` TCB-XTU-008);
- valid, invalid and malformed evidence for the change, the model and generator
  of section 16 extended to cover it, and mutation entries for each new check;
- the mechanized model of section 17 changed to state the new core, with its
  proofs, so that `tools/formal/check.sh` and `architecture_formal_model` pass;
- an RFC when the change is substantial, and the soundness review of
  `.agents/skills/cppl-soundness-review`.

Documentation, implementation hardening and mechanization may evolve without
a language release or a calculus version bump when they preserve the admitted
semantics. Such changes still require soundness review and the applicable
regression and proof gates; a change to proof or artifact compatibility must
follow the corresponding versioning rules.

The `static_assert`s on the term and proof formers make an added alternative
fail to compile until every site deciding its meaning has been reviewed.
