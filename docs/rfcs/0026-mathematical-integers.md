# RFC 0026: The mathematical integers @Z and @N

## Status

Accepted. `STATUS.md`: `IMPLEMENTED` (Case analysis and induction status, "Mathematical integers `@Z` and `@N`"). Normative text: `docs/SPEC.md` §19.1, WORD-004, CXXTYPE-004 to
CXXTYPE-008 and CXXTYPE-011 to CXXTYPE-014; the calculus: `docs/KERNEL.md`
sections 2, 3, 5, 9, 12 and 14; trust impact: `docs/TRUST.md` (TCB-CORE-001,
TCB-CORE-004, TCB-CORE-006). The formal core became `cppl-core-0.11.0` and the
kernel `cppl-kernel-0.11.0`. The Rocq model of `formal/rocq` mechanizes the same
type separately. This RFC left `@N` induction, `@N` termination measures and
`@Seq`, `@Set` and `@Map` out; [RFC 0036](0036-guarded-induction-and-keyed-observations.md)
adds them.

## Summary

`@Z` and `@N` were specified (SPEC.md §19.1) and refused. They now reach the
kernel as one more integer type: `int(0, signed)`, the integer type of width 0,
whose range is every integer and whose wrap is the identity. Width 0 is no
machine width, so no machine type changes. No term, proposition or proof former
is added, no rule is added, and the evidence format is unchanged: evidence names
the type `(int 0 s)` as it names any other.

`@N` is not a kernel type. It is `@Z` at its nonnegative values: a binder or a
parameter of `@N` carries `0 <= n` as membership, and every `@N` subtraction and
every `@N(x)` owes a nonnegative result.

A machine value enters the integers only through `@Z(x)` or `@N(x)`, which are
exact. Nothing leaves them: a specification relates a machine result to an
integer one by equating `@Z(result)` with it. Both domains erase completely,
and a domain written where the program runs is refused.

## Motivation

Machine arithmetic wraps or is undefined, so a contract that states an exact
sum, a bound on an intermediate value or a property no width admits (`z < z + 1`)
had to be restated through representability side conditions or could not be
stated at all. SPEC.md §19.1 promised exact integers for exactly this, and
FOUNDATIONS.md already reads every machine value as one.

## Goals

- `@Z` and `@N` in Law and proof parameters, quantifier binders, contract and
  loop clauses and ghost declarations, with exact `+`, `-`, `*`, `/`, `%`, unary
  `-` on `@Z`, and the six comparisons.
- Exact conversions `@Z(x)` and `@N(x)` from every modeled integer type, and
  between the two domains.
- No change to any machine type's behavior in the kernel, byte for byte.
- No new axiom, rule, former or dependency; the kernel's arithmetic stays the
  bounded 128-bit arithmetic it was, with overflow rejected.

## Non-goals

- `@Seq`, `@Set` and `@Map`. They are refused as specified and not provided.
- Induction over `@N` (INDUCT-001) and `@N` termination measures (§22.5). The
  kernel's induction rule stays over unsigned machine types.
- A conversion from a domain back to a machine integer (CXXTYPE-007 forbids an
  implicit one, and no explicit one is provided).
- Protection from macros named `Z` or `N` (CXXTYPE-008). C++L reads the
  preprocessed text, so a macro is expanded before `@` is seen.
- Integers of unbounded magnitude in the kernel's arithmetic (below).

## Proposed syntax

Unchanged from SPEC.md §19.1:

```cpp
law successor_is_greater()
    proves (forall (@Z z) { z < z + 1 });

verified int add(int a, int b)
    expects (@Z(a) + @Z(b) <= 2147483647 && @Z(a) + @Z(b) >= -2147483648)
    ensures (@Z(result) == @Z(a) + @Z(b))
{
    return a + b;
}
```

An integer literal operand of a domain operation denotes its exact value at
that domain. Any other machine operand is refused: `z + x` must be written
`z + @Z(x)`.

## Static semantics

### The core

`@Z` is `int(0, signed)` (KERNEL.md 3). `int(0, unsigned)` is not a type. At
`@Z`:

- `range(@Z)` is every integer and `wrap(@Z, v)` is `v`, so `add_wrap`,
  `sub_wrap` and `mul_wrap` are exact and normalize over exact integer
  polynomials.
- `add_fits`, `sub_fits` and `mul_fits` are ill-typed: nothing overflows.
- `quot` and `rem` truncate toward zero, as at every type; `quot(a, -1)` is the
  exact negation.
- The order folds that use a least or greatest value apply only to machine
  types: no value bounds `@Z`.
- `convert` into `@Z` is the exact value; `convert` from `@Z` into a machine
  type wraps, as every conversion into that type does.
- Linear translation gives a variable of `@Z` no bounds, states a ring term
  without a wrap variable, and translates a conversion out of `@Z` with one.

The kernel's values stay within the 128-bit arithmetic it already had. A
literal of `@Z` has magnitude at most `2^127 - 1`, and a fold, coefficient or
constant that would leave that bound fails the check with
`NormalizationBudgetExhausted`, never wraps (KERNEL.md 14, SPEC.md
CXXTYPE-014). A proof that needs a larger integer is refused.

### Lowering

The projector writes each `@Z` and `@N` of the analysis text as `$Z` or `$N`,
the same number of bytes, so every recorded offset and column stays put, and
declares, before the first token and only in a text that writes a domain, the
scoped enumerations `$Z` and `$N` with the operators a domain has. A scoped
enumeration converts implicitly to nothing, which is the domain's rule, and
Clang resolves every operation to one of those declarations. The bridge reads
each back as the exact operation it names at the integer type of width 0;
elaboration and VIR carry `@Z` as width 0 signed and `@N` as width 0 unsigned,
and obligations lower both to `int(0, signed)`, adding `0 <= n` for `@N`.

No machine condition applies at width 0: no overflow, no quotient overflow, no
conversion range. Division and remainder owe a nonzero divisor; `@N`
subtraction owes `b <= a`; `@N(x)` owes `0 <= x` at the type of `x`.

### Automation

Automation is unchanged and untrusted. It proves integer goals through the
linear translation the kernel checks. Its enumeration of a small type's values
is restricted to machine types, since no list of values covers `@Z`.

## Runtime semantics

None. Every domain is in text the program run lacks: a Law, a proof, a contract
or loop clause, or a ghost declaration. A domain anywhere else is refused
(CXXTYPE-013).

## C++ interoperability

The domains never reach C++. `$Z` and `$N` exist only in the analysis text, and
a program that writes either is refused, so the analysis can never confuse a
program's name with a domain.

## Safety

Every step fails closed: an unknown `@` spelling, `@Seq`/`@Set`/`@Map`, a
program's `$Z` or `$N`, a domain at run time, a machine operand that is not a
literal, a negative `@N` literal, a cast into a domain other than `@Z(x)` or
`@N(x)`, and any cast out of one are refused with a diagnostic. An integer past
the kernel's bound is a rejected check.

## Trust impact

The kernel grows by one supported type and the code paths that treat it: the
`is_unbounded` case of typing (`lit`, the representability predicates), of
normalization (exact folds with overflow rejection, the machine-only order
folds) and of linear translation (unbounded variables, no wrap variable, the
wrap of a conversion out). These are TCB under TCB-CORE-001, TCB-CORE-004 and
TCB-CORE-006 (TRUST.md 5.1). The projector's substitution, the bridge's reading
of the domain operators and the `@N` obligations are correspondence TCB, as
every lowering is. Nothing is axiomatized.

## Erasure

Complete. A domain is only in proof-only text, which erasure removes; the
declarations of `$Z` and `$N` are generated proof-only text. The e2e test checks
that the runtime text holds no `@`, `$` or ghost name and compiles it with
`-pedantic-errors -Werror`.

## Diagnostics

- `@Z is a mathematical domain, which has no runtime representation: ...
  (SPEC.md CXXTYPE-004)`, at each place written.
- `'@Seq' is a mathematical domain this implementation does not provide yet`.
- `'@Q' is not a C++L mathematical domain: ... (SPEC.md CXXTYPE-005)`.
- `'$Z' is how C++L writes @Z for Clang, so a program cannot name it`.
- `there is no implicit conversion between a machine integer and a
  mathematical domain; write @Z(x) or @N(x) (SPEC.md 19.1)`.
- `a value of @Z has no conversion back to a machine integer: ...
  (SPEC.md CXXTYPE-007)`.
- `a negative value is not a valid @N literal (SPEC.md 19.1)`.
- An unproven `@N` subtraction, `@N(x)` or nonzero divisor is part of the goal
  of the claim it is written in, which is then not proven.

## Alternatives considered

- A new kernel type former for `@Z`. Rejected: an integer type of width 0
  reuses every term, rule and evidence form, and the change is confined to the
  places that read a type's range.
- Arbitrary-precision integers in the kernel (GMP or a bignum). Rejected: a new
  dependency in the TCB. The 128-bit bound with rejection covers specifications
  over 64-bit machine values with room to spare.
- `@N` as a kernel type. Rejected: membership and formation obligations state
  it in the existing logic, with nothing more to trust.
- `_Z`/`_N` as the analysis spelling. Rejected: libc++ uses `_N`.
- Class types for `$Z`. Rejected: a class has constructors and conversions to
  rule out; a scoped enumeration has none.
- Implicit `@N` to `@Z`. Rejected for now: SPEC.md states no implicit
  conversion for the domains, and `@Z(n)` costs nothing.

## Testing strategy

- Kernel: `tests/kernel/integer_domain_test.cpp`, the `z` rows of the
  normalization, translation and verdict edge tables, the independent model
  (`kernel_model.cpp`) and its generator, and evidence round trips with a fuzz
  seed (`tests/fuzz/corpus/evidence/integers`).
- Source: `tests/e2e/integer_domains.sh` over `tests/fixtures/integer_domains.cpp`
  in C++17, C++20 and C++23; `tests/negative/integer_domains.sh` with seventeen
  refused programs and their exact diagnostics; refused twins in
  `tests/fixtures/negative/twins/`; an erasure-equivalence pair
  (`tests/fixtures/equivalence/integer_domains.cpp`); a projection unit test.
- Mutations: the `integers-*` and `domains-*` entries of
  `scripts/test-mutations.sh`.

## Compatibility

Every machine type behaves as before, byte for byte. Evidence naming
`(int 0 s)` was malformed before and is now well-formed; no evidence that was
accepted changes meaning. The kernel and core version strings change, so every
cached proof is rechecked.

## Unresolved questions

- `@N` induction and termination measures.
- `@Seq`, `@Set` and `@Map`.
- Whether `@N` should convert implicitly to `@Z`.
- Macro protection for the domain spellings, which needs the unpreprocessed
  text.
