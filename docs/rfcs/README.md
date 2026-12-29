# C++L RFC Process

Major C++L design changes are proposed through RFCs.

The RFC process exists because seemingly small syntax changes can alter:

- theorem meaning;
- type-system soundness;
- C++ compatibility;
- runtime semantics;
- erasure;
- trusted computing base.

---

# When an RFC is required

Use an RFC for changes involving:

- new language syntax
- new keywords
- new proof rules
- new type constructors
- changes to equality
- changes to normalization
- changes to termination
- changes to memory semantics
- new unsafe operations
- new trusted mechanisms
- ABI-affecting language features
- changes to proof erasure
- major solver integration
- concurrency semantics

Small diagnostics, bug fixes, tests, and implementation refactors usually do not require an RFC unless they reveal a semantic ambiguity.

---

# File naming

Use:

```text
NNNN-short-title.md
```

Example:

```text
0001-law-declarations.md
0002-refinement-types.md
0003-pointer-provenance.md
```

---

# RFC template

````markdown
# RFC NNNN: Title

## Status

Draft

## Summary

One paragraph describing the proposal.

## Motivation

What problem does this solve?

## Goals

- ...

## Non-goals

- ...

## Proposed syntax

```text
...
```
````

## Static semantics

Define:

- typing rules
- proof obligations
- equality interaction
- refinement interaction
- termination interaction

## Runtime semantics

What remains after proof erasure?

What code executes?

## C++ interoperability

How does the feature interact with:

- ordinary C++
- templates
- overload resolution
- ABI
- standard library
- constexpr
- exceptions
- FFI

## Safety

What invalid programs must be rejected?

## Trust impact

Does this enlarge the trusted computing base?

If yes, why?

## Erasure

What is removed?

What remains?

Why is runtime behavior preserved?

## Diagnostics

What should errors look like?

## Alternatives considered

What other designs were considered?

## Drawbacks

What becomes harder?

## Testing strategy

Include:

- positive cases
- negative cases
- adversarial cases
- soundness regressions

## Compatibility

Does this break existing C++L?

Does this affect supported C++ versions?

## Unresolved questions

- ...

````

---

# Decision standard

An RFC should not be accepted merely because the syntax is convenient.

For proof-relevant changes, the proposal must answer:

```text
What does this mean mathematically?

How is it checked?

What is trusted?

What executes at runtime?

Can unsafe C++ forge it?

Can it be erased?

How does it interact with actual C++ semantics?
````

---

# RFC index

The status is the one each RFC states. How far an accepted RFC is implemented, and
how well the implementation is tested, is in [STATUS.md](../STATUS.md).

| RFC | Title | Status |
| --- | ----- | ------ |
| [0001](0001-single-return-contracts.md) | Body-derived single-return contracts | Implemented |
| [0002](0002-verified-call-composition.md) | Compositional verified calls | Implemented |
| [0003](0003-path-sensitive-verification.md) | Path-sensitive verification and integer comparisons | Implemented |
| [0004](0004-locals-and-assignments.md) | Straight-line locals and assignments | Implemented |
| [0005](0005-cxx-types-case-analysis-induction.md) | Proof case analysis and induction over C++ types | Accepted; refined by 0013, 0026 and 0036 |
| [0006](0006-machine-arithmetic.md) | Machine arithmetic: normalization and linear arithmetic | Implemented; extended by 0019 |
| [0007](0007-loops-and-invariants.md) | Loops against explicit invariants | Implemented |
| [0008](0008-quantified-and-implicational-propositions.md) | Quantified and implicational propositions | Implemented |
| [0009](0009-conjunction.md) | Conjunction evidence | Implemented |
| [0010](0010-formal-connective-composition.md) | Formal connective composition | Implemented |
| [0011](0011-disjunction.md) | Disjunction | Implemented |
| [0012](0012-refinement-types.md) | Refinement and indexed refinement types | Implemented |
| [0013](0013-proof-decomposition.md) | Generic proof decomposition | Implemented |
| [0014](0014-memory-validity-obligations.md) | Storage, memory validity and effects | Accepted, in progress |
| [0015](0015-canonical-language-surface.md) | Canonical language surface | Accepted |
| [0016](0016-indexed-observation.md) | Indexed observation | Draft; implemented for fixed arrays |
| [0017](0017-cross-translation-unit-verification.md) | Cross-translation-unit verification metadata | Accepted, implemented |
| [0018](0018-verified-member-functions.md) | Verified member functions | Accepted, implemented |
| [0019](0019-signed-arithmetic-and-division.md) | Signed arithmetic, division and integer conversions | Accepted, implemented |
| [0020](0020-verified-containers-and-lifetime.md) | Verified standard containers, views and storage generations | Accepted, implemented as a subset |
| [0021](0021-runtime-checked-refinement-construction.md) | Runtime-checked refinement construction | Accepted, implemented |
| [0022](0022-v1-verified-subset.md) | The V1 verified C++ subset | Accepted |
| [0023](0023-existential-quantification.md) | Existential quantification | Accepted, implemented |
| [0024](0024-proof-let.md) | Proof `let` | Accepted, prototype |
| [0025](0025-virtual-functions.md) | Verified virtual functions and dispatched calls | Accepted, implemented in a closed world |
| [0026](0026-mathematical-integers.md) | The mathematical integers `@Z` and `@N` | Accepted, implemented |
| [0027](0027-constructors.md) | Verified constructors and construction | Accepted, implemented |
| [0028](0028-destructors.md) | Verified destructors and scope-exit destruction | Accepted, implemented |
| [0029](0029-base-conversion.md) | Derived-to-base conversion | Accepted, implemented |
| [0030](0030-floating-point.md) | Floating point on a proven IEEE 754 model | Accepted, partial |
| [0031](0031-memory-safety-profile.md) | Memory Safety Profile and Verified Resource Capabilities | Accepted, in progress; targets 1.3.0 |
| [0032](0032-clang-language-interoperability.md) | Clang Language Interoperability and Mixed-Language Verification | Accepted |
| [0033](0033-quotient-bounds.md) | Bounds through a quotient by an unknown divisor | Accepted, implemented |
| [0034](0034-checked-arithmetic-builtins.md) | Checked arithmetic builtins | Accepted, implemented |
| [0035](0035-nullable-capabilities.md) | Capabilities of a pointer that may be null | Accepted, implemented |
| [0036](0036-guarded-induction-and-keyed-observations.md) | Guarded natural induction and keyed observations | Accepted, implemented |
| [0037](0037-function-invariants.md) | Function invariants | Proposed and implemented for review |
| [0038](0038-trusted-memory-use.md) | Using a trusted memory Law at a program point | Draft |
| [0039](0039-specification-consistency.md) | Contract, storage and erasure consistency | Proposed and applied for review |
| [0040](0040-derived-kernel-definitions.md) | Dependent families and structural recursion by expansion | Proposed and applied for review |
| [0041](0041-annex-x-lifetimes.md) | Confined scalar lifetimes | None stated |
| [0042](0042-coroutine-protocol.md) | Coroutine frames with immediate resumption | None stated |
| [0043](0043-named-module-contracts.md) | Contracts across named module boundaries | None stated |
| [0044](0044-cxx26-model-configuration.md) | C++26 library model configuration | Implemented for the Clang 22 source profile |
| [0045](0045-mathematical-law-schemas.md) | Mathematical Law schemas | Targeted for 1.2.0 |
| [0046](0046-dependent-schema-specialization.md) | Dependent mathematical specializations | Targeted for 1.2.0; extends 0045 |
| [0047](0047-mathematical-arithmetic-models.md) | Mathematical arithmetic and finite collections | Targeted for 1.2.0 |
| [0048](0048-mathematical-correspondence.md) | Mathematical input grammar and import correspondence | Superseded by 0049; draft for 1.2.0 |
| [0049](0049-parametric-laws.md) | Parametric Laws in ordinary C++L | Targeted for 1.2.0; supersedes the public schema and driver proposals of 0045 to 0048 |
| [0050](0050-typed-law-replay.md) | Typed Law reduction certificates | Implementation proposal for 1.2.0, supplementing 0049 |
| [0051](0051-family-and-structure-telescopes.md) | Ordered parameters for families and structures | C++L 1.2.0 |
| [0052](0052-finite-index-domains.md) | Finite index domains in mathematical Laws | C++L 1.2.0; extension of 0050 |
| [0053](0053-parametric-collections.md) | Parametric sequences and multiplicities | C++L 1.2.0; complements 0051 |
| [0054](0054-identity-and-logical-equivalence.md) | Identity and logical equivalence in typed Law replay | Design analysis for C++L 1.2.0 |
| [0055](0055-written-proofs-of-mathematical-laws.md) | Written proofs of mathematical Laws | Accepted for C++L 1.2.0 |
| [0060](0060-canonical-logical-connectives.md) | Canonical logical connectives | Accepted for C++L 1.2.0 |
| [0061](0061-proof-bindings.md) | Inferred proof bindings and value bindings | Accepted for C++L 1.2.0; extends 0024 |
| [0062](0062-collection-constructions.md) | Collection constructions in typed Laws | Implemented for C++L 1.2.0 in typed Law units |
| [0064](0064-typed-quotients.md) | Quotient types in typed Law units | Implemented in part for C++L 1.2.0 |
| [0065](0065-repeated-contract-clauses.md) | Repeated `expects` and `ensures` clauses | Accepted for C++L 1.2.0 |
| [0066](0066-structural-induction-and-premise-instances.md) | Structural induction and premise instances in mathematical Laws | Accepted for C++L 1.2.0 |
| [0067](0067-congruent-reads-in-sequence-equations.md) | Congruent reads in equations of collection constructions | Accepted for C++L 1.2.0 |
| [0068](0068-collection-terms.md) | Collection terms in typed Law certificates | Accepted for C++L 1.2.0 |
| [0069](0069-incomplete-kernel-values.md) | Incomplete kernel values: valueless variants and empty Boxes | Accepted, implemented |
| [0070](0070-boolean-term-cases.md) | The cases of a Boolean term in a typed Law | Accepted for C++L 1.2.0 |
| [0071](0071-default-refinement-indices.md) | Default indices in proof-only refinement applications | Accepted for C++L 1.2.0 |
| [0073](0073-distinct-reference-parameters.md) | Reference parameters stated to be different objects | Accepted for C++L 1.2.0 |
| [0074](0074-pointee-values-in-contracts.md) | The object a pointer parameter designates, in a contract | Accepted for C++L 1.2.0 |
| [0075](0075-exception-objects-in-handlers.md) | The exception object a handler takes by reference | Accepted for C++L 1.2.0 |
| [0076](0076-reference-members-of-guards.md) | Reference members a destructor writes through | Accepted for C++L 1.2.0 |

---

# Accepted RFCs

An accepted RFC becomes part of the intended language direction.

The normative language semantics must then be reflected in `SPEC.md`.

Implementation status should be tracked separately.

An accepted RFC does not imply that the feature already exists.

---

# Rejected RFCs

Rejected RFCs should remain in history when useful.

The purpose is to preserve design reasoning and avoid repeatedly reopening already-explored dead ends without new evidence.

---

# Guiding principle

C++L language evolution should prefer:

```text
explicit semantics
+
small trusted core
+
strong guarantees
```

over:

```text
convenient syntax
+
implicit behavior
+
unclear proof meaning
```
