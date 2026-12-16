# RFC 0035: Capabilities of a pointer that may be null

## Status

Accepted. `STATUS.md`: `PROTOTYPE` (Memory model status, "Capabilities under a null test"). Its rule is `SPEC.md` VERIFIED-046. No kernel primitive, rule or formal model
is added: a capability is tracked where the body is lowered and owed where a
call is made, never as a kernel proposition (RFC 0014 §10).

## Summary

A precondition may state `p == nullptr || writable(p)`, or
`p != nullptr -> writable(p)`, for a pointer parameter `p`: the function writes
through `p` only where it tested `p` not null. The body holds `writable(p)` on
the routes a test `p != nullptr` selects, and a caller owes it only of a pointer
that may not be null.

## Motivation

Programs often take an optional out-pointer, `bool* out` written only where
the caller passed one, to report a secondary result. `writable(p)` alone makes
every caller pass storage, and `p != nullptr` proves only that the pointer is
not null (VERIFIED-037), so the body's
`if (out != nullptr) { *out = false; }` was refused.

## Goals

- State an optional out-parameter's capability in its precondition.
- Hold the capability only where the body tested the pointer.
- Keep every caller's obligation sound: a capability held under a test meets
  only one owed under a test.

## Non-goals

- The sized form, `p == nullptr || writable(p, n)`.
- A postcondition reading what was written through `p`, which a postcondition
  holding no capability cannot read (VERIFIED-038).
- `if (p)`, the conversion of a pointer to `bool`, which stays refused.
- A null pointer constant passed as an argument, which the bridge does not
  model and still refuses where it is passed.

## Semantics

VERIFIED-046. The null test and the capability name the same parameter, and a
verified body cannot reassign a parameter, so the test stays true on the route
it selects. The route is the one `lower_condition` lowers for the outcome, so
`a != 0 && p != nullptr` grants it on the route both hold, and `!(p == nullptr)`
on the route the negation selects.

## Trust impact

None added to the kernel. The frontend's reading of the clause and the bridge's
reading of the test are correspondence code (`TRUST.md` TCB-EFFECT-009).

## Erasure

The precondition is erased with the contract; the null test is the program's
own and stays.

## Diagnostics

A write without the test names the condition the contract states it under. A
call handing a pointer held under a test to a callee that owes the capability
whatever the pointer is says that the contract states it only where the pointer
is not null.

## Alternatives considered

A kernel proposition for capabilities would let any proposition condition one,
at the price of a calculus change; RFC 0014 §10 keeps them contextual. Reading
`p != nullptr` as `writable(p)` would contradict VERIFIED-037.

## Testing strategy

`tests/fixtures/nullable_capabilities.cpp`, driven by
`tests/e2e/nullable_capabilities.sh`, verifies writes under each form of the
test, in a conjunction, passed on to a nullable callee and handed from a strict
caller, and runs them. `tests/negative/nullable_capabilities.sh` refuses a write
with no test, on the null route, a nullable pointer handed to a strict callee,
the sized form, a test of another pointer and a trusted law admitting one.
Mutation rows show that dropping the route test, granting the wrong route,
letting a nullable capability meet a strict one, dropping the frontend's name
check and admitting one in a trusted law are caught (`nullable-capability-*`
in `scripts/test-mutations.sh`).

## Compatibility

A contract that did not state the form is read as before, and keeps its
identity: the condition is folded into the top bit of the capability's kind in
the contract's identity.

## Implementation

`compiler/frontend/src/formal_projection.cpp` reads the form as
`NullableCapability`; `clang/src/formal.cpp` builds the capability with
`nullable`; `clang/src/control.cpp` holds the tested parameter on the route its
test selects, and `clang/src/lowering.cpp` grants a nullable capability only
there; `compiler/obligations/src/contracts_evaluation.cpp` lets a nullable
capability meet only a nullable one.
