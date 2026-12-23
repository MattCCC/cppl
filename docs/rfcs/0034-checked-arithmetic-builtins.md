# RFC 0034: Checked arithmetic builtins

## Status

Accepted. `STATUS.md`: `IMPLEMENTED` (Machine arithmetic status, "Checked arithmetic builtins"). Its rules are `SPEC.md` 29.8 (ARITH-015 to ARITH-017). The builtins are
compiler extensions, not constructs of the C++ language Annex X enumerates, so
the verified subset's construct rows do not change. No kernel primitive, rule or formal model is added: what a builtin
stores and returns is stated with the core's wrapping operations and
representability tests (`KERNEL.md` 5, RFC 0019), whose meaning
`formal/rocq` already proves.

## Summary

`__builtin_add_overflow(a, b, &r)`, `__builtin_sub_overflow` and
`__builtin_mul_overflow` become verifiable in a verified body. Each computes the
exact sum, difference or product of `a` and `b`, stores it in `r` reduced
modulo `2^width` into `r`'s type, and returns whether the exact result is not
a value of that type. Every evaluation is defined, so none owes anything.

## Motivation

C++ has no checked integer arithmetic of its own, and the portable way to add,
subtract or multiply signed integers without undefined behavior is either a
pre-check on every operation, which C++L verifies today, or these builtins,
which GCC and Clang both provide and which compile to the processor's overflow
flag. Programs that check every sum, difference and product for overflow use
the builtins. C++L refused every one, because its third argument is an
address-of (CONSTRUCT-022), so no function using them could be verified.

## Goals

- The three type-generic builtins verify where C++ evaluates them on every path
  of the expression they stand in, or as an operand of a condition's `&&` or
  `||`, with their result read as a value.
- What they store and return is the C++ meaning, stated with existing kernel
  primitives, and proven nothing about beyond it.
- `&` stays refused everywhere else.

## Non-goals

- The typed variants (`__builtin_sadd_overflow` and its kin) and
  `__builtin_*_overflow_p`, which no program in view uses.
- Operands of a type holding values the stored type does not: their exact
  result is not the exact result at the stored type, and computing it needs a
  wider core type.
- An object written through a pointer, a member or an element: only a local of
  the function or the referent of a reference parameter.

## Semantics

Let `T` be the type of `*r`, and let `a` and `b` be of types whose every value
is a value of `T`. Converting each to `T` then changes no value, so the exact
result of `a op b` is the exact result of the converted values, and:

- the builtin stores `wrap_T(a op b)`, the core's `add_wrap`, `sub_wrap` or
  `mul_wrap` at `T` (`KERNEL.md` 5): the exact result reduced modulo `2^w`,
  which is the value GCC and Clang document and C++20's modular conversion
  gives;
- the builtin returns `!fits_T(a, b)`, the negation of the core's `add_fits`,
  `sub_fits` or `mul_fits` at `T` (RFC 0019): one exactly when the exact
  result is not a value of `T`.

Both are total, so the call owes nothing (ARITH-015). It is a write of `r`, and
the expression it stands in reads the value it returns where it stands, exactly
as the expression reads an assignment's (`SPEC.md` EXPR-002, ARITH-017): the
operands are read first, at the values they hold before the write, so
`__builtin_mul_overflow(p, k, &p)` multiplies the `p` it was handed.

## Admitted form (ARITH-016)

- The callee is one of the three builtins, which Clang declares itself and a
  program cannot redeclare.
- The third argument is `&x` for a name `x` of a local of automatic storage
  duration or of a parameter, by value or by reference; the reference's
  referent is what is written.
- `x` is of a signed or unsigned standard integer type or plain `char`; not
  `bool`, an enumeration, a character type of its own, a 128-bit type, a
  `volatile` object or a bit-field.
- Each operand is of such a type, holding only values of `x`'s type.
- The call is evaluated wherever the expression it stands in is, or is an
  operand of an `if` condition's `&&` or `||`, which is evaluated on its own
  route (EXPR-015); an arm of `?:` is refused.
- Nothing else in the full-expression reads or writes `x` unsequenced with the
  call (EXPR-002).

A use outside this form is refused by name. The address it takes escapes
nothing: no pointer outlives the call, so `x` stays a local nothing else
reaches.

## Trust impact

None added. The bridge's reading of the call is in the trusted bridge
(`TRUST.md` TCB-EFFECT-008) as every reading of a C++ construct is; the
mutation rows below hold it to the meaning above.

## Erasure

The builtins are ordinary C++ and are left as written.

## Diagnostics

Each refusal names the builtin and the rule: a conditional evaluation, an
object that is not a local or a parameter, a type the builtin is not modeled
at, an operand wider than the stored type.

## Alternatives considered

- Model the builtins as trusted library summaries. Rejected: they are part of
  the compiler, their meaning is fixed, and a summary would make every claim
  resting on one assumption-dependent.
- Model address-of in general. Rejected for this RFC: it needs the pointer
  capability model of RFC 0014 for the whole program, where the builtin needs
  only a write of a named object.

## Testing strategy

`tests/fixtures/overflow_builtins.cpp`, driven by `tests/e2e/overflow_builtins.sh`
in C++17, C++20 and C++23, verifies each builtin at signed and unsigned types:
returned, negated, in an initializer, as a statement whose flag is discarded, as
an `if` condition and as an operand of its `||`, with a reference parameter,
with narrower operands, with an operand that is the object written, and in a
loop. The program runs, and its erasure, compiled by Clang alone, runs the same.
`tests/fixtures/negative/overflow_builtins_claims.cpp` makes one claim past each
of those functions, the stored value read where the flag may be true among
them, and `tests/negative/overflow_builtins.sh` pins each refusal at its line.
`overflow_builtins_refusals.cpp` refuses each excluded form by name, and
`overflow_builtins_ill_formed.cpp` pins what Clang itself refuses. Mutation rows
in `scripts/test-mutations.sh` show that swapping the stored or tested
operation, dropping the negation or the operand conversion, admitting an
excluded form, losing the loop's write or the route a condition's operand is
lowered on, and losing the case analysis on a representability test are each
caught.

## Compatibility

A unit using the builtins was refused; it now verifies. Nothing that verified
changes.

## Implementation

`clang/src/overflow_builtins.cpp` reads the call; `nested_effects.cpp` and
`effect_steps.cpp` lower it as a side effect, and `control.cpp` lowers the
effects of an `if` condition's `&&` and `||` operands on their own routes;
`write_scan.cpp` keeps the builtin's `&x` from counting as an escape and counts
its write where a loop carries it. `vir::BinaryOp` gains `AddWrapping`,
`SubWrapping`, `MulWrapping`, `AddOverflows`, `SubOverflows` and
`MulOverflows`; `compiler/obligations/src/generate_terms.cpp` states them with
`add_wrap` and `!add_fits` and their kin, and `definedness.cpp` owes nothing of
them. Proof search (`compiler/automation/src/boolean_cases.cpp`) splits cases
on a representability test as it does on a comparison, so a contract reading
the stored value under the flag is proven by the kernel's existing rules; no
kernel rule or primitive is added.
