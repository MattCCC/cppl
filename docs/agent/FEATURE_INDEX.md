# Feature index

First lookup for any implementation task. Find the feature, then extract its
rules from the canonical specification:

```sh
cppl-spec-rules extract --feature refinement-types
```

Rule families are the `[FAMILY-NNN]` anchors inside `docs/SPEC.md`. Sections are
given as a navigation aid; the rule IDs are what code and tests cite, because
section numbers move and rule IDs do not.

## Core language

| Feature | Rule families | SPEC | Grammar | Foundations | Trust |
| --- | --- | --- | --- | --- | --- |
| Normative terminology | `TERM-*` | §1 | — | — | — |
| C++ superset relationship | `CXX-*`, `SRCCOMPAT-*` | §2, §60 | §1 | — | §9 |
| Contextual words | `WORD-*` | §3 | §1 | — | — |
| Semantic domains | `DOMAIN-*` | §4 | — | Propositions as types | §7 |
| Propositions | `PROP-*`, `BOOL-*` | §5, §6 | — | Propositions as types | — |
| Logical equality | `EQ-*`, `REFL-*` | §7, §16 | — | Equality | — |
| Quantification | `FORALL-*`, `EXISTS-*` | §8, §9 | §28 | Universal/Existential | — |

## Specification and proof

| Feature | Rule families | SPEC | Grammar | Foundations | Trust |
| --- | --- | --- | --- | --- | --- |
| Laws | `LAW-*`, `LAWIMPL-*` | §10, §47 | §3 | Propositions as types | §15, §16 |
| Contracts | `CONTRACT-*`, `CONTRACTCOMP-*` | §11, Annex R | §6, §10–13 | Hoare logic | §6 |
| Entry values `old(e)` | `CONTRACT-009`, `CONTRACT-011`, `CONTRACT-012`, `VERIFIED-031`, `JUDGMENT-006`, `WORD-001`, `WORD-007` | §11.4, §12.9, Annex A.3, F.4 | §13 | Hoare logic | §13, §36.3 |
| Reference parameters stated to be different objects (`distinct-references`) | `STORAGE-012`, `STORAGE-002`, `CONSTRUCT-022`, `TUBOUND-004` | §12.10, Annex E.1, X.22 | — | Hoare logic | §14.1 |
| The object a pointer parameter designates, in a contract (`pointee-values`) | `STORAGE-013`, `CONTRACT-024`, `VERIFIED-037`, `VERIFIED-039`, `TUBOUND-004` | §11.4, §12.10, Annex E.1, F.4 | — | Hoare logic | §14.1 |
| Verification IR and [portable scalar modules](../../tools/cppl-vir/README.md) (`verification-ir`) | `VERIFIED-001`, `VERIFIED-003`, `TRUSTED-002`, `TRUSTED-003`, `UNSAFE-003`, `CONTRACT-001`, `CONTRACT-002`, `LOOP-002`, `LAW-007`, `TU-004` | §11, §12, §24, §26, §27, §44 | — | — | §10, §11 |
| `verified` | `VERIFIED-*` | §12 | §8 | Weakest preconditions | §6, §27 |
| Verified member functions | `CLASS-008`–`CLASS-015`, `CLASS-022`–`CLASS-042`, `CONTRACT-005`, `CONTRACT-008`–`CONTRACT-010`, `CONTRACT-014` | §11.9, Annex F.5.1, F.10 | §8 | Storage, capabilities and framing | §21, §21.1 |
| Virtual functions and dispatched calls | `CLASS-006`, `CLASS-016`–`CLASS-018`, `CLASS-021`, `CONTRACT-014`, `CONTRACT-015`, `TUBOUND-001` | §11.11, Annex F.10, L.1 | §8 | Storage, capabilities and framing | §21.1 |
| Constructors and construction | `CONTRACT-011`, `CLASS-004`, `CLASS-015`, `CLASS-019`, `REFINEOBL-007`, `DEFINEDBEHAVIOR-010`, `COVERAGE-055` | §11.10, Annex F.6, I.9, N.55 | §38 | Storage, capabilities and framing | §21 |
| Destructors and scope-exit destruction | `CONTRACT-012`, `CLASS-005`, `CLASS-015`, `CLASS-016`, `CLASS-020`, `CLASS-044`, `STMT-008`, `DEFINEDBEHAVIOR-010`, `DEFINEDBEHAVIOR-026`, `COVERAGE-056` | §11.10, Annex C.10, F.7, N.56, T.26 | §38 | Storage, capabilities and framing | §21, §23 |
| Derived-to-base conversion, multiple and virtual inheritance, downcasts and RTTI | `CLASS-015`, `CONSTRUCT-148`–`CONSTRUCT-151`, `CONSTRUCT-065`, `CONSTRUCT-074`, `DEFINEDBEHAVIOR-017`, `EXPR-023`–`EXPR-025`, `EXPR-031`, `COVERAGE-029`, `COVERAGE-053`, `TUBOUND-005`, `TUBOUND-013` | Annex F.5.1, N.29, N.53, T.17, X.65, X.74, X.148–X.151 | — | Storage, capabilities and framing | §21 |
| `pure` and verified pure definitions | `PURE-*`, `SPECEXPR-003`, `ARITH-010`, `ARITH-011` | §13, §14.3, §29.6 | §9 | Termination and consistency | §13 |
| Specification expressions | `SPECEXPR-*`, `ADMISSIBLE-*` | §14, Annex U | §6 | — | — |
| Proof declarations | `PROOF-*`, `PROOFSRC-*` | §15, Annex H | §4, §5 | Curry–Howard | §4, §13 |
| Written proofs and Law applications (`written-proofs`) | `LAW-*`, `PROOF-*`, `PROOFSRC-*`, `FORALL-*`, `REFL-*`, `PROP-*`, `BOOL-*` | §5–8, §10, §15, Annex H | §3–5 | §28–31 | §5, §6 |
| Mathematical Law schemas (`math-schemas`) | `SCHEMA-*`, `FORALL-003` | §10.7, §8.2 | §3.1, §29, §33 | Ordered substitution, parametric collections and propositions | Mathematical schema correspondence |
| Case analysis | `CASE-*` | §20 | §5.7, §5.9, §18 | Abstract nominal values, structural case analysis, product decomposition | §4, §19 |
| Checked contradiction, case omission and impossible runtime paths | `CASE-004`, `CASE-005`, `CASE-011`–`CASE-016`, `VERIFIED-023`, `VERIFIED-045`, `WORD-002`, `WORD-010`, `WORD-011`, `ERASE-016` | §20.2, §20.6, §12.7, §3, §36 | §1, §5.6, §5.7 | Contradiction and explosion | §5.1, §6, §19 |
| Induction | `INDUCT-*` | §21 | — | Induction | §4 |
| Counterexamples (`counterexamples`) | `CEX-*` | §50 | — | — | §6 |
| Ghost state | `GHOST-*`, `ERASE-011` | §25, §36.4 | §21 | — | §29 |

## Types

| Feature | Rule families | SPEC | Grammar | Foundations | Trust |
| --- | --- | --- | --- | --- | --- |
| Refinement types and default indices | `REFINE-*`, `REFINEOBL-*`, `DEP-009`, `ERASE-019` | §17, Annex I | §14–16 | Refinement typing | §10 |
| Runtime-checked refinement construction | `RUNTIMECHECK-*`, `ERASE-012`, `ORTHOCHECK-*`, `INTERACT-022`, `INTERACT-023`, `INTERACT-041`, `CORPUS-034`, `EDGECASE-079` | §28, §36.5, §57, Annex V.15, V.16 | — | Refinement typing | §26.3, §31.1, §36 |
| Dependent/indexed types | `DEP-*` | §18 | §16 | Dependent type theory | — |
| Reasoning over C++ types | `CXXTYPE-*` | §19 | §17, §20 | — | — |
| Mathematical integers `@Z`, `@N` | `CXXTYPE-004`–`CXXTYPE-008`, `CXXTYPE-011`–`CXXTYPE-014`, `WORD-004` | §19.1 | — | Machine integer domains | §5.1 |
| Mathematical collections `@Seq`, `@Set`, `@Map` | `CXXTYPE-005`, `CXXTYPE-006`, `CXXTYPE-015`, `CXXTYPE-016` | §19.1 | — | Abstract nominal values | §5.1 |

## Execution semantics

| Feature | Rule families | SPEC | Grammar | Foundations | Trust |
| --- | --- | --- | --- | --- | --- |
| Termination, recursion and totality | `TERMINATION-*`, `CORRECT-*`, `LOOP-001`, `LOOP-003`, `LOOP-006` | §22, §23, §24.3 | §25–§27 | Termination and consistency | §12.1 |
| Function invariants (`function-invariants`) | `CONTRACT-003`, `CONTRACT-016`–`CONTRACT-024`, `VERIFIED-007`, `VERIFIED-008`, `CLASS-043` | §11 | Function specification clauses | Predicate transformers | Contract boundaries |
| Loop invariants | `LOOP-*` | §24 | §25, §26 | Hoare logic | — |
| Machine arithmetic | `ARITH-*`, `DEFINEDBEHAVIOR-001`–`DEFINEDBEHAVIOR-003`, `EXPR-031` | §29, §31, Annex B.20, Annex T | — | Machine integer domains, arithmetic normalization and certificates | §5.2, §17 |
| Built-in integer SMT search (`machine-arithmetic`, `refinement-types`) | `EQ-009`–`EQ-011`, `PROOF-002`, `REFINEOBL-004` | §7, §15, Annex I | — | §36, §37, §129 | §6.1 |
| Floating point | `FLOAT-*` | §30 | — | — | — |
| Undefined behavior | `UB-*`, `DEFINEDBEHAVIOR-*` | §31, Annex T | — | — | §9 |
| Memory and lifetime | `MEM-*`, `STORAGE-*` | §32, Annex E | — | Storage, capabilities and framing | §10 |
| Resource calculus of the memory safety profile (RFC 0031): resource state, judgments, certificates | `MEM-008`–`MEM-023` | §32.7 | — | Storage, capabilities and framing | §15 |
| Resource intrinsics and resource contracts of the memory safety profile (RFC 0031): `owns`, `alive`, `aliases`, `disjoint`, `borrows`, the guarded capability, contract transfer | `MEM-024`–`MEM-033`, `MEM-019` | §32.8 | §1, §32 | Storage, capabilities and framing | §15 |
| Library models of the memory safety profile (RFC 0031 workstream D): configuration, statements, asserted summaries | `STDOBL-044`–`STDOBL-063` | Annex Y.44 | — | Storage, capabilities and framing | §28.4 |
| Memory safety profile (RFC 0031): policies, runtime domain, closure and claim, and their record in verification interfaces | `MEM-034`–`MEM-046`, `MEM-053`, `MEM-054` | §32.9, §32.11 | — | Storage, capabilities and framing | §37 |
| Modeled program of a body under the memory safety profile (RFC 0031 C2): the lowering's allow-list | `MEM-047`–`MEM-052`, `MEM-055` | §32.10 | — | Storage, capabilities and framing | §14 (`TCB-MEM-006`) |
| Bit-fields | `DECLCOVER-011`, `CONSTRUCT-122`, `MEM-007`, `ARITH-008`, `ARITH-013` | §29, §32, Annex S.10, Annex X | — | Machine integer domains, arithmetic normalization and certificates | §17, §21 |
| Standard library operations in verified functions (`standard-library`) | `STDMODEL-001`, `STDMODEL-003`–`STDMODEL-005`, `STDOBL-019`–`STDOBL-026`, `STDOBL-043` | Annex J, Annex Y | — | Machine arithmetic, storage and framing | §28 |
| Verified sequences and storage generations (`std::array`, `std::vector`, `std::string`, `std::string_view`, `std::span`) | `STDMODEL-010`–`STDMODEL-027`, `STDMODEL-002`, `STDMODEL-006`, `STDMODEL-007`, `STORAGE-008`, `STDOBL-018`, `VERIFIED-048` | Annex J.17, J.1, J.2, J.7, J.8, J.9 | — | Storage, capabilities and framing | §28.1 |
| Exceptions (`exceptions`) | `EXCEPT-*`, `EXCEPTCONCUR-*`, `CONSTRUCT-101`–`CONSTRUCT-103` | §33, Annex K, Annex X | Ordinary C++ | — | §23 |
| Concurrency | `CONCUR-*` | §34 | — | — | — |

## Trust boundaries

| Feature | Rule families | SPEC | Grammar | Foundations | Trust |
| --- | --- | --- | --- | --- | --- |
| `unsafe` boundaries and unsafe dependencies | `UNSAFE-*`, `BOUNDARYEX-010`, `INTERACT-018` | §26, Annex O.12 | §22, §23 | — | §26, §35, §36 |
| `trusted` and explicit memory requests | `TRUSTED-*`, `VERIFIED-044`, `VERIFIED-047` | §27, §12.10 | §24 | — | §25, §35, §36 |
| Trust propagation and assumption closure | `TRUSTED-*`, `PROOFSRC-005`, `STATUS-002` | §27.1, §27.4, §38, Annex H.12 | §5, §24 | §7.3, §98, §130 | §3.2, §25, §35, §36 |
| Runtime validation | `RUNTIMECHECK-*` | §28 | — | — | §22 |
| [C++ source modes, native entry points, Objective-C++, JNI, Node-API, WebAssembly, assembly, OS APIs and FFI contracts](features/cpp-integration.yaml) | `CXX-*`, `WORD-006`, `WORD-008`, `MODULE-001`, `SRCCOMPAT-001`, `FFI-*`, `ABI-001`, `ABI-002`, `ARITH-014`, `TUBOUND-004`, `TUBOUND-005`, `TUBOUND-013`, `CONSTRUCT-104`, `COVERAGE-080`, `EDGECASE-095`, `INTERACT-018`, `VERIFIED-042`, `BIND-001`, `BIND-003` | §2, §3, §35, §35.1, §37, §45, Annex L | — | — | §9, §26, §27, §30 |
| Verification statuses | `STATUS-*`, `STATUSPROMO-*` | §38, §39 | — | — | §27 |
| Fail-closed conformance | `FAILCLOSED-*`, `PROOFFAIL-*`, `SPECFAIL-*` | §52–54 | — | — | §28 |
| Soundness requirement | `SOUND-*`, `LANGVERIFY-*` | §58, §59 | — | Trusted proof kernel | §2, §4 |

## Lowering

| Feature | Rule families | SPEC | Grammar | Foundations | Trust |
| --- | --- | --- | --- | --- | --- |
| Erasure | `ERASE-*`, `ERASEMATRIX-*`, `IRRELEVANCE-*` | §36, §55, Annex M | — | — | §8.1, §29 |
| ABI semantics | `ABI-*` | §37 | — | — | §30, §31 |
| Calls from verified code | `CALL-*`, `BOUNDARY-*` | §40, §41 | — | — | §17 |
| Templates | `TEMPLATE-*` | §42, Annex G | — | — | — |
| Translation units and modules | `TU-*`, `MODULE-*`, `TUBOUND-*` | §44, §45, Annex L | — | — | §18 |
| Contracts across translation units (verification interfaces) | `TUBOUND-*`, `TU-002`–`TU-004` | Annex L.1, L.2.1, §44 | — | §114 | §31, §31.1 |
| Headers shared with native consumers (erased headers) | `TU-005`–`TU-010`, `ERASE-017`, `TUBOUND-003`, `TUBOUND-005` | §44.1, §36 | — | — | §29 (`TCB-ERASE-013`) |
| Evidence bound to its implementation (objects, libraries, links) | `BIND-*`, `TUBOUND-005`, `TUBOUND-010` | Annex L.2.2, L.5 | — | — | §31.1, §31.2 |

## Normative catalogues

These annexes are mechanical per-construct coverage requirements. Each entry
carries one anchor ID; consult the annex directly when implementing a specific
construct.

| Catalogue | Rule family | SPEC |
| --- | --- | --- |
| Verification coverage requirements | `COVERAGE-*` | Annex N |
| Exhaustive semantics by source construct | `CONSTRUCT-*` | Annex X |
| Standard-library model obligations | `STDOBL-*`, `STDMODEL-*` | Annex Y, Annex J |
| Declaration coverage | `DECLCOVER-*` | Annex S |
| Conformance corpus requirements | `CORPUS-*` | Annex W |
| Cross-feature interaction rules | `INTERACT-*` | Annex V |
| Semantic edge cases | `EDGECASE-*` | Annex Z |

`INTERACT-*` (Annex V) is mandatory reading for any feature work. Most defects
in a verifier are cross-feature, not single-feature.
