# RFC 0039 — Contract, storage and erasure consistency

## Status

Proposed and applied for review in the 1.2.1 development revision. This
supersedes the unreleased 1.2.0 text. [SPEC.md](../SPEC.md) remains the
authority for meaning and [GRAMMAR.md](../GRAMMAR.md) for syntax.

## Summary and motivation

A reader following the entry and return checklists could omit the function
invariant added by [RFC 0037](0037-function-invariants.md). The arithmetic
chapter read as if every pure function were an unconditional total definition.
The alias rule attributed disjointness to *non-overlapping* lifetimes, where
storage reuse is possible. The erasure and feature tables obscured which checks
actually run. These discrepancies affect which facts a verifier may use.

## Goals and non-goals

Make the rules agree at declaration, verification, call, erasure and reporting
boundaries. Retain the existing proof calculus, acceptance checks, supported
C++ modes and profile scope. This revision adds no proof rule, capability,
trusted assumption, runtime operation or syntax.

## Proposed syntax and static semantics

Existing syntax suffices.

```cpp
verified void clear(unsigned& n)
    invariant (n <= 8u)
{
    n = 0u;
}
```

- Apply CONTRACT-016 before interpreting VERIFIED-007, VERIFIED-008 and
  CONTRACTCOMP-002. The caller owes the bound at entry. The body owes it
  again on normal return, with the new value. The clause grants no access
  to storage and cannot replace a required result specification. A refined
  return type can supply that specification even with only an explicit
  `expects` clause. Match the two uses of `assume` to PROOF-008.
- Read ARITH-011 with PURE-007, PURE-008 and SPECEXPR-006. Purity alone
  permits no unfolding. Require totality for logical definitions and check
  definedness where an operation is evaluated. A guarded application owes
  its guard. A contract-characterized call supplies only its contract.
- State the operand conditions of SPECEXPR-002 and EXPR-016 explicitly.
  For unsigned `x` and `y`, `y == 0u || x / y > 0u` guards the division.
  Reversing the operands requires a nonzero divisor even if the second
  disjunct would be true. Both operands must always be side-effect-free.
- Apply VERIFIED-039 and MEM-009 to live storage in the selected C++ mode.
  Reusing an address does not transfer facts about the old object. Refuse
  unsupported overlaps. Apply MEM-041 to the actual scope of the claim and
  preserve the limits of MEM-043 and MEM-053. State the required proof of
  MEM-023 independently of implementation progress.

## Runtime semantics, C++ interoperability and erasure

Clang determines C++ binding, layout, lifetime and runtime behavior. Function
and loop clauses erase. A path contradiction or case split leaves an empty
statement (ERASE-016). Keep the ordinary branch and the requested validator
call (ERASE-012). Neither changes representation, linkage or the native ABI.

## Safety, trust impact and diagnostics

A guard can support a static proof. Only explicit `validate<R>(e)` creates a
validation site, with its concrete value, path and recorded dependencies.
Neither a foreign result nor a non-null address grants a memory capability.
Retain existing failure diagnostics for missing contracts, undefined operations,
unproved preconditions, stale facts and unsupported storage. No new trusted
component or automatic upgrade of evidence is permitted.

## Alternatives and drawbacks

Editing only the explanatory references would leave conflicting normative
instructions. Keeping the old version would make two different texts share
one freeze record. A fresh document revision costs downstream readers a
version update and requires refreshing the G17 digests.

## Testing strategy

- Check stable rule identifiers, grammar coverage and both frozen digests.
- Exercise preserved and broken invariants, missing result contracts,
  guarded and contract-characterized pure calls, invalid dereferences,
  aliasing writes and profile claims with open entries.
- Check retained explicit validation, erased proof statements, construction
  of ordinary C++ and cross-unit import refusal. Exercise Annex O examples
  with both successful and rejected cases. A rejection for unrelated syntax
  does not establish the intended check.

## Compatibility and unresolved questions

The compiler version advances to 1.2.1. The verification semantics remain
`cppl-verification-21`, interface format 4, kernel and core 0.17.0. Existing
artifact compatibility checks continue to apply. Keep all existing rule IDs.
The full implementation and mechanization requirements remain tracked in
[STATUS.md](../STATUS.md). This review does not certify complete conformance.
