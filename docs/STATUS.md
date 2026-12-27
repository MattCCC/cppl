# CPPL Status

This page reports the implementation maturity of CPPL for C++L (C++ with
Laws), its only supported language. No frontend for another language exists.

**1.2.0 is in development.** The [release criteria](#120-release-criteria)
remain open. The supported profile is the [verified subset](#verified-c-subset-status)
on Linux x86-64. Production readiness still requires kernel review and
release validation.

**Language specification frozen:** No, C++L 1.2.0 is unreleased.\
**Proof system frozen:** No - active kernel development with semantic versioning\
**ABI guarantees:** No

[Language](#core-language-status) · [Proofs](#proof-system-status) ·
[Contracts](#contracts-status) · [Refinements](#refinement-status) ·
[C++ safety](#c-safety-status) · [Native output](#proof-erasure-status) ·
[Tooling](#developer-tooling-status) · [V1 gates](#v1-closure)

# Status meanings

Each row applies to its stated scope. [SPEC.md](SPEC.md) defines the language.
[ROADMAP.md](ROADMAP.md) sets the milestones. [CHANGELOG.md](../CHANGELOG.md)
records fixes and changes by release.

| Status        | Meaning                                                                                                                  |
| ------------- | ------------------------------------------------------------------------------------------------------------------------ |
| `SPECIFIED`   | Semantics or architecture have been documented, but no conforming implementation exists yet.                             |
| `PROTOTYPE`   | Experimental implementation exists, but semantics or implementation may change substantially.                            |
| `PARTIAL`     | Implementation exists, but important required behavior is still missing.                                                 |
| `IMPLEMENTED` | Intended behavior is implemented and covered by relevant tests.                                                          |
| `VERIFIED`    | Implementation exists and additionally satisfies the project's required formal or equivalence checks for that component. |
| `BLOCKED`     | Work cannot safely proceed until another semantic or architectural issue is resolved.                                    |
| `NOT STARTED` | No implementation work exists yet.                                                                                       |
| `NOT PLANNED` | Outside the implementation plan.                                                                                         |

# Promotion rules

Executable work qualifies as `PROTOTYPE`. A working implementation with
required behavior missing is `PARTIAL`. Promotion to `IMPLEMENTED` requires
the defined semantics, passing positive and negative tests, regression
coverage, adequate diagnostics and documented trust impact. Promotion to
`VERIFIED` also requires the component's formal or equivalence checks.
A demonstration, a solver result or a successful compilation alone cannot
justify either promotion.

# Current milestone

CPPL 1.2.0 targets the [mathematical foundation](ROADMAP.md#120---production-ready-mathematical-foundation).
The current compiler checks Laws and function contracts in the supported
subset, erases proof constructs and uses Clang for native compilation.
The [end-to-end tests](evidence/control-flow.md) include both accepted
and refused programs. The [V1 release record](#v1-closure) covers a narrower
set of guarantees.

# 1.2.0 release criteria

No release candidate has completed these gates. The [development measurements](evidence/1.2.0.md)
identify the builds used for individual checks.

| Group                                   | Current limit or remaining evidence                                                                                                                                   |
| --------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Production readiness                    | Release candidate selection and maintainer review of the kernel are open.                                                                                             |
| Semantic completeness                   | The [grammar inventory](#grammar-coverage) is checked. Review against all mandatory specification rules remains open.                                                 |
| M5 and M6                               | `IMPLEMENTED`. Repeat the [integrated replay checks](evidence/m5-m6.md) on the release commit.                                                                        |
| M7                                      | `PARTIAL`. [Native refinement](#native-kernel-refinement-m7) still requires universal correspondence and release validation.                                          |
| Mechanical verification in Rocq         | `PARTIAL`. The [model proofs](evidence/kernel.md#mathematical-model) require a release audit.                                                                         |
| Regression and adversarial tests        | A full mutation run reported survivors and build errors. A clean full run is outstanding.                                                                             |
| Compatibility, ABI and interoperability | Exported verified functions have declaration checks (TCB-ABI-001). The [RFC 0032 matrix](evidence/1.2.0.md#rfc-0032-acceptance-matrix) needs macOS and iOS execution. |
| Performance                             | [Development measurements](evidence/1.2.0.md#compile-time-and-memory) are available. Comparison with an earlier release remains open.                                 |
| Diagnostics and reproducibility         | The release record is open.                                                                                                                                           |
| External validation                     | [Z3 userPropagator, TinyXML-2 and fmt](evidence/1.2.0.md#validation-on-an-external-project) have CMake builds, selected proofs and recorded refusals.                   |

# What C++L does not currently claim

Until implementation reaches the appropriate status, CPPL does **not** claim:

- production readiness: not before the release criteria of 1.2.0 hold
  ([ROADMAP.md](ROADMAP.md#120---production-ready-mathematical-foundation)) and the
  maintainer's review of the kernel is done (README, "Status"), and never outside
  the admitted subset on the tested platform
- memory safety of a program: the profile is incomplete and its goal is 1.3.0
- that the native kernel, the compiler or the machine code refines a mechanized
  model: the Rocq results are about the models they name (M7, `TRUST.md` 5.5, 41)
- verified C++ compatibility
- a completed release audit of the [implemented proof kernel](#proof-system-status)
- general dependent type checking beyond fixed-carrier indexed refinements
- completed theorem proving
- completed refinement solving
- sound C++ pointer verification
- sound concurrency verification
- complete verified machine arithmetic (see
  [Machine arithmetic status](#machine-arithmetic-status) for what is refused)
- verified standard-library implementations (the container models are trusted
  summaries, `TRUST.md` 28.1)
- completed proof erasure
- completed Clang integration
- integration with external SMT solvers such as cvc5 and Z3
- a stable ABI
- a stable proof artifact format
- verification of programs written in any language other than C++: other
  frontends, such as a possible CPPL Rust, are an architectural direction only

Documentation of a feature is not evidence that the feature has been implemented.

# Core language status

| Capability                                            | Status        |
| ----------------------------------------------------- | ------------- |
| C++L language mission                                 | `IMPLEMENTED` |
| Genuine C++ superset model                            | `IMPLEMENTED` |
| `law` declarations                                    | `IMPLEMENTED` |
| [Mathematical Law schemas](#mathematical-law-schemas) | `PARTIAL`     |
| rejection of Law `ensures`                            | `IMPLEMENTED` |
| `proves` clauses                                      | `IMPLEMENTED` |
| proof declarations                                    | `IMPLEMENTED` |
| scoped proof references                               | `IMPLEMENTED` |
| proof identifier keywords                             | `IMPLEMENTED` |
| `refl` / `exact` / `apply`                            | `IMPLEMENTED` |
| proof instantiation `q(t)`                            | `IMPLEMENTED` |
| `expects` clauses on laws                             | `IMPLEMENTED` |
| `assume`                                              | `IMPLEMENTED` |
| `rewrite`                                             | `IMPLEMENTED` |
| `contradiction`                                       | `IMPLEMENTED` |
| multi-statement proof bodies                          | `IMPLEMENTED` |
| proof `let`                                           | `IMPLEMENTED` |
| inferred `let h = e;`                                 | `IMPLEMENTED` |
| value `let s : D = init;`                             | `IMPLEMENTED` |
| complementary comparisons                             | `IMPLEMENTED` |
| proof case analysis `cases`                           | `IMPLEMENTED` |
| case splits in verified code                          | `IMPLEMENTED` |
| `bool` cases `true`/`false`                           | `IMPLEMENTED` |
| proposition types                                     | `IMPLEMENTED` |
| explicit `Eq<T>` propositions                         | `IMPLEMENTED` |
| direct proposition proofs                             | `IMPLEMENTED` |
| universal quantification                              | `IMPLEMENTED` |
| implication                                           | `IMPLEMENTED` |
| conjunction                                           | `IMPLEMENTED` |
| logical equivalence                                   | `IMPLEMENTED` |
| disjunction                                           | `IMPLEMENTED` |
| existential quantification                            | `IMPLEMENTED` |
| dependent types                                       | `IMPLEMENTED` |
| symbolic refinement indices                           | `IMPLEMENTED` |
| indexed collection membership                         | `IMPLEMENTED` |
| refinement types                                      | `IMPLEMENTED` |
| algebraic data types                                  | `NOT PLANNED` |
| runtime pattern matching                              | `NOT PLANNED` |
| impossible-state elimination                          | `IMPLEMENTED` |
| impossible runtime paths                              | `IMPLEMENTED` |
| definitional equality                                 | `IMPLEMENTED` |
| propositional equality                                | `IMPLEMENTED` |
| normalization                                         | `IMPLEMENTED` |
| `induction`                                           | `IMPLEMENTED` |
| well-founded recursion                                | `IMPLEMENTED` |
| termination checking                                  | `IMPLEMENTED` |
| `expects` on functions                                | `IMPLEMENTED` |
| `ensures` on functions                                | `IMPLEMENTED` |
| `old(e)` entry values                                 | `IMPLEMENTED` |
| `pure`                                                | `IMPLEMENTED` |
| `verified`                                            | `IMPLEMENTED` |
| verified-call composition                             | `IMPLEMENTED` |
| path-sensitive `if`/`else`                            | `IMPLEMENTED` |
| integer comparison predicates                         | `IMPLEMENTED` |
| locals and assignments                                | `IMPLEMENTED` |
| `invariant` on loops                                  | `IMPLEMENTED` |
| partial-correctness contracts                         | `IMPLEMENTED` |
| `ghost`                                               | `IMPLEMENTED` |
| `unsafe`                                              | `IMPLEMENTED` |
| `trusted`                                             | `IMPLEMENTED` |
| `decreases`                                           | `IMPLEMENTED` |
| proof erasure                                         | `IMPLEMENTED` |

The mission row covers the pipeline from Laws to native output for the
supported subset. The ledger and cross-feature tests exercise that pipeline
across translation units, including the refused counterparts
(`e2e_integration_ledger`, `negative_integration_ledger`, `e2e_cross_feature`,
`negative_cross_feature`). The release criteria are tracked separately.

See [contextual names](evidence/cpp.md#contextual-words-and-names) and
[proof declarations and quantifiers](evidence/proofs.md).

## Mathematical Law schemas

The [acceptance matrix](evidence/typed-laws.md) links each supported
case to its tests, mutations and proof obligations.

| Area | What the checker verifies | Limits |
| --- | --- | --- |
| [Proofs and reuse](rfcs/0050-typed-law-replay.md) | Structural proofs and `exact` applications within a unit or across matching interfaces | Each use must discharge the specialized premises. A first-order [projection](rfcs/0049-parametric-laws.md) establishes only its checked claim. |
| Quantifiers | Universal instances, existential witnesses and independently scoped subgoals | Search is bounded. An abstract type can be empty. |
| [Algebraic properties](rfcs/0050-typed-law-replay.md#selecting-instances-of-quantified-premises) | Selected universal instances, chains of equalities and composition of implications, including expanded properties and dictionary calls | Search can miss a valid path. Each operation still needs evidence of the property at the requested types. |
| Functions and pairs | Typed lambdas, dependent calls, pair projections, explicit transport and type inference through collections and rigid family arguments | No implicit function extensionality or conversion between distinct indices. |
| [Families and structures](rfcs/0051-family-and-structure-telescopes.md) | Ordered parameters, universe levels and dictionary operations | A unary `@Type` carrier requires level zero. Algebraic laws require evidence. |
| [Finite domains](rfcs/0052-finite-index-domains.md) | Symbolic bounds, empty domains and guarded witnesses | Removing a binder requires an independent body or a proof that the domain is empty. |
| [Collections](rfcs/0053-parametric-collections.md) | Typed sequences, sets, maps, reflected key equality and multiplicities; member and index notation (`s[i]`, `m[i, j]`, `s.size()`, `S.contains(x)`) with one certificate per observation | A lookup needs a bound or membership proof, written or taken from a branch case or named premise; the left operand of `==>` is none. Samples alone cannot establish collection equality. |
| Definitions and arithmetic | Helper expansion, constructor cases, scalar quotients with function parameters over scalars and Euclidean congruence | Constructor cases provide no induction hypothesis. Quotient operations need representative independence. A Law over a quotient binds only scalars, earlier quotients and functions over scalars, and a quotient has one scalar carrier: other binders are refused by name. |

Rocq proves properties of the modeled reductions. Full correspondence
between the native decoder and those models remains open.

# Grammar coverage

| Check                                                  | Status        | Regression                      |
| ------------------------------------------------------ | ------------- | ------------------------------- |
| EBNF inventory and stage mappings                      | `IMPLEMENTED` | `architecture_grammar_coverage` |
| Rule citations in the suites linked to each production | `IMPLEMENTED` | `architecture_grammar_coverage` |
| Registered regression citations for core rules         | `IMPLEMENTED` | `architecture_grammar_coverage` |

The [production matrix](agent/GRAMMAR_COVERAGE.tsv) links 91 productions
to 109 registered suites. These include 31 schema productions, ten concrete
mathematical productions and eight productions for the memory profile.
Every production except `observation` has a positive suite that
compiles its program in C++17, C++20 and C++23; for every schema and concrete
production, for omitted cases, range-based `for`, ghost and `unsafe`
declarations, the four `let` forms and the `readable`/`writable` and guarded
capabilities of a resource contract that suite is
`conformance_grammar_productions`, which also rechecks the evidence and runs
each program it compiles.
Each linked suite must cite a rule for that production, and every listed
rule needs a citation in a linked suite. The core audit checks regression
citations for all 395 rules in sections 5–24 of the draft specification.
These checks establish traceability. Semantic completeness remains open.

# Proof system status

| Capability                                                | Status        |
| --------------------------------------------------------- | ------------- |
| Core proof calculus                                       | `IMPLEMENTED` |
| Propositions-as-types model                               | `IMPLEMENTED` |
| Trusted proof kernel architecture                         | `IMPLEMENTED` |
| Kernel implementation                                     | `IMPLEMENTED` |
| Proof-term representation                                 | `IMPLEMENTED` |
| Proof-term binary/serialized format                       | `IMPLEMENTED` |
| Equality checking                                         | `IMPLEMENTED` |
| Substitution                                              | `IMPLEMENTED` |
| Dependent application of type families                    | `IMPLEMENTED` |
| Universal introduction                                    | `IMPLEMENTED` |
| Universal elimination                                     | `IMPLEMENTED` |
| Implication introduction                                  | `IMPLEMENTED` |
| Implication elimination                                   | `IMPLEMENTED` |
| Hypothesis context                                        | `IMPLEMENTED` |
| Equality substitution (rewriting)                         | `IMPLEMENTED` |
| Conditional elimination                                   | `IMPLEMENTED` |
| Machine-arithmetic normal form                            | `IMPLEMENTED` |
| Linear arithmetic (certificates)                          | `IMPLEMENTED` |
| Conjunction introduction/elimination                      | `IMPLEMENTED` |
| Disjunction introduction/elimination                      | `IMPLEMENTED` |
| Falsity elimination                                       | `IMPLEMENTED` |
| Existential introduction/elimination                      | `IMPLEMENTED` |
| Induction checking                                        | `IMPLEMENTED` |
| Dedicated refinement kernel rules                         | `NOT PLANNED` |
| Normalization engine                                      | `IMPLEMENTED` |
| Kernel termination checker (recursive kernel definitions) | `IMPLEMENTED` |
| Serialized proof certificate format                       | `IMPLEMENTED` |
| Kernel fuzzing (in-suite, structural)                     | `IMPLEMENTED` |
| Kernel fuzzing (persistent fuzz target)                   | `IMPLEMENTED` |
| Kernel property testing                                   | `IMPLEMENTED` |
| Kernel rejection tests                                    | `IMPLEMENTED` |
| Mechanized core calculus                                  | `IMPLEMENTED` |
| Meta-theory / soundness proofs                            | `IMPLEMENTED` |

These rows cover the nineteen-rule calculus of `cppl-core-0.18.0`.
The native kernel checks a proof term against its proposition. The
[derived operations](KERNEL.md#derived-definitions) apply fixed-carrier
families at constant or symbolic indices and check primitive recursion
at concrete ranks 0 through 128 by expansion into acyclic definitions.
Recursive C++ functions still require separate descent obligations.

Rocq proves checker soundness in every model and constructs a model
for every ordered admission. The [native correspondence](#native-kernel-refinement-m7)
and release gates remain open.
See [kernel rules and rechecking](evidence/kernel.md) and
[case analysis and induction](#case-analysis-and-induction-status).

## Abstract observation core

Nominal abstract values and typed logical projections have independent
malformed-evidence and substitution tests. [Decomposition providers](evidence/proofs.md#decomposition-providers)
cover proof parameters and supported reads from storage.

# Mathematical foundation status

| Area                            | Status        |
| ------------------------------- | ------------- |
| Curry–Howard foundation         | `IMPLEMENTED` |
| Dependent type theory direction | `IMPLEMENTED` |
| Inductive reasoning             | `IMPLEMENTED` |
| Equality model                  | `IMPLEMENTED` |
| Hoare-style contracts           | `IMPLEMENTED` |
| Weakest-precondition reasoning  | `IMPLEMENTED` |
| Refinement typing               | `IMPLEMENTED` |
| SMT-assisted reasoning          | `IMPLEMENTED` |
| Exact core calculus             | `IMPLEMENTED` |
| Formal typing rules             | `IMPLEMENTED` |
| Formal reduction rules          | `IMPLEMENTED` |
| Formal substitution rules       | `IMPLEMENTED` |
| Formal erasure theorem          | `IMPLEMENTED` |
| Mechanized soundness model      | `IMPLEMENTED` |

The [foundation proofs and tests](evidence/foundations.md) cover propositions
as types of checked evidence, fixed-carrier indexed refinements, induction
over unsigned integers and mathematical naturals, and typed equality
transport. [Hoare triples](evidence/foundations.md#hoare-triples) express
partial correctness with distinct normal and exceptional exits.
[Termination](evidence/control-flow.md#termination-and-totality) requires
separate evidence.

The [executable judgments](evidence/kernel.md#executable-foundation-judgments)
implement typing, reduction, substitution and proof checking for
[`cppl-core-0.18.0`](KERNEL.md). [Refinement typing](evidence/refinements.md#families-and-indices)
uses predicates over fixed carriers as described in [FOUNDATIONS.md](FOUNDATIONS.md).
The built-in [SMT search](evidence/automation.md#smt-assisted-integer-reasoning)
constructs kernel evidence for guarded integer constraints within fixed budgets.
Source [induction](#case-analysis-and-induction-status) and
[refinements](#refinement-status) have separate implementation records.
Rocq proves soundness for the [modeled checker](evidence/kernel.md#mathematical-model).
Correspondence with native execution remains open.

## Reference checker and evidence

| Replay component                                        | Implementation | Regression evidence                                                                 |
| ------------------------------------------------------- | -------------- | ----------------------------------------------------------------------------------- |
| M5 executable reference checker and differential runner | `IMPLEMENTED`  | `formal_coq_samples`, `formal_coq_stress_0` through `formal_coq_stress_7`           |
| M5 observation and accounting protocol                  | `IMPLEMENTED`  | `formal_capture_ledgers`, `formal_coq_capture_smoke`, `formal_coq_closure_protocol` |
| M6 typed evidence and indexed collection snapshots      | `IMPLEMENTED`  | `formal_coq_evidence`, `formal_coq_refinement`                                      |
| M6 anchored multi-unit replay and tamper rejection      | `IMPLEMENTED`  | `formal_coq_build_replay`, `formal_replay_build_snapshot`                           |

**M5 is `IMPLEMENTED`.** The [reference checker](evidence/kernel.md#reference-checker)
agreed with the native kernel on 260,110 differential samples and all
recorded judgments from 17,242 calls. The [observation record](evidence/m5-m6.md#observed-suite)
accounts for explicit assumptions and obligations without a candidate
separately. An obligation without a candidate has no checker verdict.

**M6 is `IMPLEMENTED`.** [Independent replay](evidence/kernel.md#evidence-publication-and-erasure)
covers individual units and explicitly listed builds with a separately
retained manifest digest. The trusted build plan determines which units
are included. The manifest cannot establish completeness of source
obligations or authenticate an untrusted producer.

The [implementation run](evidence/m5-m6.md) passed both assumption audits,
all 28 formal tests and the anchored three-unit replay. Tests caught all
70 replay mutations. The [formal CI gates](CI.md#m5-and-m6-exit-evidence)
apply again to the release commit.
See [TRUST.md](TRUST.md) for TCB-META-002, TCB-META-003 and TCB-RECHECK-004.

## Native kernel refinement (M7)

**M7 is `PARTIAL`.** Rocq proves that the interpreter running the captured
kernel refines the reference checker. A proof for every execution of the
compiled C++ kernel is still open. M5 and M6 have separate release checks.

### Native kernel verification results

| M7 objective                              | Status    | What the proof covers                                                                                                                                                                                                    | Required for completion                                                                                                           |
| ----------------------------------------- | --------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | --------------------------------------------------------------------------------------------------------------------------------- |
| Universal native refinement               | `PARTIAL` | `check_holds` connects the captured `check` to the model. `source_refinement` and `source_termination` cover admitted interpreter calls.                                                                                 | Relate every reachable host execution from entry to return or unwind to the model, including every permitted evaluation order.    |
| Execution semantics                       | `PARTIAL` | The interpreter models object storage, arithmetic, container operations, allocation failures and exception paths.                                                                                                        | Establish representation, library behavior, resource limits, object lifetimes and unwinding for every reachable C++ operation.    |
| Exclusion of reachable undefined behavior | `PARTIAL` | `completed_live_check` excludes undefined and terminated exits for the modeled completions it covers. `written_bytes_safe` proves bounds, alignment and byte preservation for every coefficient store on a checked path. | Derive the necessary invariants and bounds from native inputs and preserve them at each step, including failed calls.             |
| Universal native soundness                | `PARTIAL` | `source_soundness` and `source_consistency` hold in the interpreter. `refinement-suffices` proves the implication from refinement.                                                                                       | Compose native refinement and UB exclusion with mathematical soundness for every published Acceptance and audit the dependencies. |

Each component status below applies to the scope in its row. `PROVEN`
describes the named mathematical result. Trusted dependencies are listed
in the [trust inventory](../tools/formal/audit/residual_trust.tsv).

| Component                             | Status        | Verified scope and remaining boundary                                                                                                                                                                                                                                                          |
| ------------------------------------- | ------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Source capture                        | `IMPLEMENTED` | `source_bytes_exact` checks the parser input against a separate hex capture of all 32 pinned paths and files. Host file identity and delivery of the byte dump remain trusted.                                                                                                                 |
| Parsing and entry resolution          | `IMPLEMENTED` | `source-is-parsed` and `entry-point` are `PROVEN` for the captured text. Parser adequacy remains trusted.                                                                                                                                                                                      |
| C++ interpreter and reference checker | `IMPLEMENTED` | All 54 [registered obligations](../tools/formal/audit/obligations.tsv) are `PROVEN` in their stated semantics. Agreement of `NativeCxx*.v` with host C++ remains trusted.                                                                                                                      |
| Checker control and evidence          | `IMPLEMENTED` | Interpreter proofs cover all 19 evidence forms, substitution, induction, typing, normalization, arithmetic tables, the linear Builder and certificate checking.                                                                                                                                |
| Caller storage and repeated calls     | `PARTIAL`     | `image_execution` derives a unique completion for each modeled plan. `retry_execution` reuses the caller image across returns and exceptions with no intervening writes. Complete host histories and pointer origins remain open.                                                              |
| Evaluation order                      | `PARTIAL`     | `entry_argument_order` covers both public guards. Of 956 direct sites, `classified_partition` separates 854 conditional return proofs and 102 checked sites. General interleavings, conversions, exceptional orders and calls outside that inventory remain open.                              |
| `FrameBuffer`                         | `PARTIAL`     | `recorded_execution` accounts for every recorded event boundary. When the conservative range fits, `single_reservation` gives one layout across all these snapshots and the completed or interrupted binder prefix. Native storage and lifetime preservation across all mutations remain open. |
| `OrderedTable`                        | `PARTIAL`     | `container_replay` and `subtract_composed` cover represented tables, borrowing, edits, zero removal and failures. The native tree representation and allocator history must hold across all callers.                                                                                           |
| Allocation and resource limits        | `PARTIAL`     | `published_intervals` covers validation and matching evidence pushes. `protect_cut` covers pending nodes and all modeled release orders after interrupted subtraction. Actual cleanup, host reservations, depth and translation bounds remain open.                                            |
| Clang 22 x86-64 `Builder::subtract`   | `PARTIAL`     | For an empty left table, `instruction_expression` recovers the difference and `scan_writes` checks the final tree and grants. `machine_diagnostic` reaches both overflow allocation calls. Nonempty cloning, callees, error construction and unwinding remain open.                            |
| Publication and replay                | `PARTIAL`     | `callable_paths` connects interpreted publication to semantic truth and arithmetic replay for callable inputs, selected orders and modeled allocation schedules. Equality with the actual host decision remains open.                                                                          |
| Release verification                  | `PARTIAL`     | The full native audit on `0438a061` covered 15,163 theorems and 771 specification definitions. All 24 registered obligations passed within their stated scope. The 13 external dependencies and the open host correspondence still require review for release.                                 |

The [verification evidence](evidence/1.2.0.md#native-kernel-checks) records
the tested revisions and configurations.

A new full audit is pending.
The host comparison covered 2,157,408 states. The Rocq comparison covered 79,976 states and 192 rule verdicts.

See [proof scope](KERNEL.md#171-native-execution-refinement-m7),
[trust boundaries](TRUST.md#55-native-kernel-correspondence-m7),
[closure criteria](ROADMAP.md#release-criteria) and
[required gates](CI.md#native-kernel-refinement-checks-m7).

# C++ integration status

The [Linux x86-64 release check](CI.md#c-integration-release-check) exercises
these profiles with Clang 22. Each `IMPLEMENTED` rating applies to the
scope in its row. [Release approval](#120-release-criteria) remains open.

| Capability                               | Status        | Tested scope                                                                                                                   | Sample checks                                                |
| ---------------------------------------- | ------------- | ------------------------------------------------------------------------------------------------------------------------------ | ------------------------------------------------------------ |
| Clang-based C++ semantic integration     | `IMPLEMENTED` | Driver and libclang release, target and configuration checks                                                                   | `negative_analysis_target`                                   |
| Clang AST bridge                         | `IMPLEMENTED` | [Resolved declarations, conversions and layouts](evidence/cpp.md#semantic-bridge)                                              | `unit_abi_snapshot_test`                                     |
| Source mapping                           | `IMPLEMENTED` | Presumed paths, locations and debug info                                                                                       | `e2e_erasure_source_mapping`                                 |
| C++ name lookup reuse                    | `IMPLEMENTED` | Argument-dependent lookup and contextual names                                                                                 | `conformance_ordinary_cpp`                                   |
| C++ overload-resolution reuse            | `IMPLEMENTED` | Constrained overloads and operator calls                                                                                       | `e2e_operator_calls`                                         |
| C++ template interoperability            | `IMPLEMENTED` | [Per-specialization contracts](evidence/cpp.md#templates-and-constraints)                                                      | `e2e_verified_templates`                                     |
| C++ `constexpr` interoperability         | `IMPLEMENTED` | Clang constant evaluation in the selected standard                                                                             | `conformance_ordinary_cpp`                                   |
| C++ exceptions model                     | `IMPLEMENTED` | [Normal and exceptional paths](evidence/contracts.md#exceptions), handlers and cleanup                                         | `e2e_exception_handlers`                                     |
| C++ RTTI model                           | `IMPLEMENTED` | [Known complete objects](evidence/cpp.md#runtime-type-information), cast chains, class identity and null tests                 | `e2e_rtti`, `e2e_verified_observations`                      |
| Local closure aliases and named calls    | `IMPLEMENTED` | Shared mutable captures, direct copies and generic specializations                                                             | `e2e_verified_observations`, `negative_lambdas`              |
| Named module verification interfaces     | `IMPLEMENTED` | [Exported contracts, Law replay and trust dependencies](evidence/cpp.md#c-language-modes) with a matching consumer declaration | `e2e_named_modules`, `e2e_safety_subset`, `e2e_law_exchange` |
| C++ ABI preservation                     | `IMPLEMENTED` | Native calls, signatures and layouts after erasure                                                                             | `e2e_abi_equivalence`                                        |
| libc++ interoperability                  | `IMPLEMENTED` | Matching library on both sides of the link                                                                                     | `e2e_native_interop`                                         |
| Existing native library interoperability | `IMPLEMENTED` | Separately built C and C++ archive                                                                                             | `e2e_native_interop`                                         |
| C interoperability                       | `IMPLEMENTED` | C linkage, dialect selection and native clients of erased headers                                                              | `e2e_c_interop`, `negative_c_interop`, `e2e_erased_headers`  |
| Objective-C++ interoperability           | `IMPLEMENTED` | [Checked C++ regions](evidence/cpp.md#interoperability) and native Objective-C with GNU libobjc                                | `e2e_objective_cpp_programs`, `e2e_objective_cpp_libraries`  |
| JNI interoperability                     | `IMPLEMENTED` | Generated JNI headers and JVM calls under `-Xcheck:jni`                                                                        | `e2e_jni`                                                    |
| N-API interoperability                   | `IMPLEMENTED` | Node-API v8 callbacks and invalid arguments                                                                                    | `e2e_napi`                                                   |
| WASM target compatibility                | `IMPLEMENTED` | [Freestanding wasm32 execution and wasm64 compilation](evidence/cpp.md#jni-node-api-and-webassembly)                           | `e2e_wasm`, `e2e_wasm_runtime`                               |

[Lambda coverage](evidence/cpp.md#lambda-expressions) remains `PARTIAL`.
General RTTI verification under COVERAGE-029 remains open. [Foreign calls
and callers](#ffi-status) have separate trust boundaries.

# C++ standard compatibility

| C++ mode | Status        | Representative coverage                                                                                | Sample checks                                                                                                     |
| -------- | ------------- | ------------------------------------------------------------------------------------------------------ | ----------------------------------------------------------------------------------------------------------------- |
| C++98/03 | `IMPLEMENTED` | Both spellings, nested templates and names that become keywords in C++11                               | `conformance_standard_modes`, `unit_words_test`, `unit_projection_test`                                           |
| C++11    | `IMPLEMENTED` | Variadic templates, lambdas, `noexcept` and `static_assert`                                            | `conformance_standard_modes`, `unit_words_test`                                                                   |
| C++14    | `IMPLEMENTED` | Generic lambdas, init-capture and loops in `constexpr` functions                                       | `conformance_standard_modes`                                                                                      |
| C++17    | `IMPLEMENTED` | Folds, aligned aggregates and `noexcept` callbacks                                                     | `conformance_standard_modes`, `conformance_ordinary_cpp`                                                          |
| C++20    | `IMPLEMENTED` | Concepts, constrained overloads, `consteval` and native module imports                                 | `conformance_standard_modes`, `conformance_ordinary_cpp`, `conformance_words_as_cpp`                              |
| C++23    | `IMPLEMENTED` | Both branches of `if consteval` and native module imports                                              | `conformance_standard_modes`, `conformance_ordinary_cpp`, `conformance_words_as_cpp`                              |
| C++26    | `IMPLEMENTED` | Clang 22 (`c++26` / `c++2c`), native pack indexing, module imports and distinct library model bindings | `conformance_standard_modes`, `conformance_ordinary_cpp`, `conformance_words_as_cpp`, `unit_resource_models_test` |

[Mode and ABI tests](evidence/cpp.md#c-language-modes) cover ordinary C++
on Linux x86-64 with Clang 22. Each mode also checks a scalar contract,
proof erasure and interface isolation. The [verification feature matrix](COMPATIBILITY.md#115-standard-mode-conformance-matrix)
and [memory profile library models](rfcs/0044-cxx26-model-configuration.md)
cover C++17 through Clang 22 C++26. In module modes the consumer supplies
the BMI and the object-bound verification interface separately. Its own
declaration must be legal under C++ module ownership (MODULE-002, TUBOUND-004).

# Verification IR status

| Capability                     | Status        |
| ------------------------------ | ------------- |
| Verification IR architecture   | `IMPLEMENTED` |
| VIR type representation        | `IMPLEMENTED` |
| VIR expression representation  | `IMPLEMENTED` |
| VIR provenance                 | `IMPLEMENTED` |
| VIR proposition representation | `IMPLEMENTED` |
| VIR control-flow model         | `IMPLEMENTED` |
| VIR state model                | `IMPLEMENTED` |
| VIR contract model             | `IMPLEMENTED` |
| VIR proof obligations          | `IMPLEMENTED` |
| VIR unsafe/trust annotations   | `IMPLEMENTED` |
| VIR serialization              | `IMPLEMENTED` |
| VIR deterministic hashing      | `IMPLEMENTED` |
| Standalone VIR verification    | `IMPLEMENTED` |
| Portable scalar loop bodies    | `IMPLEMENTED` |
| Portable Optional and sums     | `IMPLEMENTED` |
| Nested portable loops          | `IMPLEMENTED` |
| Portable break and continue    | `IMPLEMENTED` |
| Cross-frontend Law replay      | `IMPLEMENTED` |
| Resource certificate replay    | `IMPLEMENTED` |
| Cross-module resource effects  | `IMPLEMENTED` |
| Closed kernel goal interchange | `IMPLEMENTED` |
| Source lowering replay         | `IMPLEMENTED` |
| C and C++ object comparison    | `IMPLEMENTED` |
| Transitive pinned Law imports  | `IMPLEMENTED` |
| Conditional Law application    | `IMPLEMENTED` |
| Selective exports and graphs   | `IMPLEMENTED` |
| Verification bundle replay     | `IMPLEMENTED` |
| Structured JSON kernel goals   | `IMPLEMENTED` |
| Paired resource replay         | `IMPLEMENTED` |
| Standalone C ABI and JSON-RPC  | `IMPLEMENTED` |
| C, Rust and TypeScript clients | `IMPLEMENTED` |
| Linux single-object .so replay | `IMPLEMENTED` |

The compiler checks module structure before generating obligations.
[Validation and archive tests](evidence/tooling.md#verification-ir-and-archives)
cover the supported in-memory and serialized models.
The [interchange tool](../tools/cppl-vir/README.md) accepts typed models
without a source parser. [Sum values](../tools/cppl-vir/README.md#sum-values)
support `optional`, `expected` and indexed `variant` with up to eight scalar
alternatives. [Structured loops](../tools/cppl-vir/README.md#loop-bodies)
support four active levels. A `break` or `continue` targets the innermost
active loop and can update its state simultaneously.

The tool accepts closed kernel questions and checks cross-module
ownership contracts through resource certificates. Portable
JSON functions cannot access caller storage or invoke unverified foreign
implementations. Source replay compares regenerated models and proofs.
Native replay also compares a rebuilt C17 or C++20 object and its strong
definitions. On Linux it can reproduce a shared library from that object.
Semantic source correspondence, final application linkage and runtime
loading remain `UNVERIFIED`. The [standalone SDK](../tools/cppl-vir/sdk/README.md)
supports replay of a complete pinned package graph. Resource certificates
retain their own assumptions and execution correspondence remains
`UNVERIFIED` even with matching names, evidence and module digests.

# Contracts status

| Capability                                        | Status        |
| ------------------------------------------------- | ------------- |
| Preconditions (supported fragment)                | `IMPLEMENTED` |
| Postconditions (supported fragment)               | `IMPLEMENTED` |
| Function invariants                               | `IMPLEMENTED` |
| Loop invariants                                   | `IMPLEMENTED` |
| Loop termination (`decreases`)                    | `IMPLEMENTED` |
| Function termination and recursion (`decreases`)  | `IMPLEMENTED` |
| Verification-condition generation (returns/paths) | `IMPLEMENTED` |
| Verification-condition generation (loops)         | `IMPLEMENTED` |
| Local versioning (declarations/assignments)       | `IMPLEMENTED` |
| Weakest-precondition engine                       | `IMPLEMENTED` |
| Contract composition                              | `IMPLEMENTED` |
| Member-function contracts (non-virtual)           | `IMPLEMENTED` |
| Virtual-function contracts and overrides          | `IMPLEMENTED` |
| Constructor contracts and construction            | `IMPLEMENTED` |
| Destructor contracts and scope-exit destruction   | `IMPLEMENTED` |
| Base classes: multiple, virtual, downcasts        | `IMPLEMENTED` |
| Contract reuse across translation units           | `IMPLEMENTED` |
| Repeated `expects` and `ensures` clauses          | `IMPLEMENTED` |

These rows cover the verified subset. Repeated clauses (CONTRACT-024) are
verified clause by clause. Calls require established
preconditions. An unresolved object identity, lifetime or dispatch target
can prevent verification (CLASS-015, CLASS-016).
See [control flow and effects](evidence/control-flow.md) and
[contracts, classes and lifetime](evidence/contracts.md).

# Refinement status

| Capability                              | Status        |
| --------------------------------------- | ------------- |
| Predicate refinements                   | `IMPLEMENTED` |
| Static refinement construction          | `IMPLEMENTED` |
| Runtime checked refinement construction | `IMPLEMENTED` |
| Refinement elimination                  | `IMPLEMENTED` |
| Refinement subtyping                    | `IMPLEMENTED` |
| Indexed refinements                     | `IMPLEMENTED` |
| Arithmetic refinement solving           | `IMPLEMENTED` |
| Bitvector refinements                   | `IMPLEMENTED` |
| User-defined refinement predicates      | `IMPLEMENTED` |

A value entering a refinement requires a proof of membership or an
explicit runtime validation. Refined parameters contribute their
predicates and every return must satisfy its declared refinement.
Constant applications in proof-only text can omit trailing indices,
including all indices in `Low<>`, when the declaration supplies typed
defaults that meet ERASE-019. Symbolic applications require all indices.
See [refinement families and aggregates](evidence/refinements.md) and
[storage and access rights](evidence/storage.md).

# Case analysis and induction status

C++L reasons over C++ types and adds no data types of its own (`SPEC.md` §19,
RFC 0005).

| Capability                                  | Status        |
| ------------------------------------------- | ------------- |
| Generic case engine (all representations)   | `IMPLEMENTED` |
| Arm binders, scope and named premises       | `IMPLEMENTED` |
| Exhaustiveness from a provider's partition  | `IMPLEMENTED` |
| Scoped-enumeration provider                 | `IMPLEMENTED` |
| Enum residual `unnamed(value)`              | `IMPLEMENTED` |
| `std::variant` provider                     | `IMPLEMENTED` |
| `std::optional` / `std::expected` providers | `IMPLEMENTED` |
| Pointer null / non-null provider            | `IMPLEMENTED` |
| Product decomposition providers             | `IMPLEMENTED` |
| Formal value model for the above            | `IMPLEMENTED` |
| Cross-provider nested decomposition         | `IMPLEMENTED` |
| Case splits on a runtime path               | `IMPLEMENTED` |
| Case facts invalidated with their version   | `IMPLEMENTED` |
| Impossible cases (`omit ... by ...`)        | `IMPLEMENTED` |
| `induction` with explicit arms / short form | `IMPLEMENTED` |
| Machine-integer induction principles        | `IMPLEMENTED` |
| Refusal of pointer induction (INDUCT-004)   | `IMPLEMENTED` |
| Mathematical-natural induction              | `IMPLEMENTED` |
| Mathematical integers `@Z` and `@N`         | `IMPLEMENTED` |
| `@Seq` `@Set` `@Map` domains                | `IMPLEMENTED` |
| Machine-to-domain conversions               | `IMPLEMENTED` |
| Domain-to-machine conversions               | `NOT PLANNED` |
| Domain spellings protected from macros      | `IMPLEMENTED` |
| Wildcard arms                               | `NOT PLANNED` |
| General-purpose algebraic data types        | `NOT PLANNED` |
| Runtime pattern matching (`match`)          | `NOT PLANNED` |

Induction supports unsigned machine integers and `@N`. Pointers have
null and non-null cases. INDUCT-004 excludes structural induction over
pointer structures and collections. See [induction tests](evidence/proofs.md#induction)
and [mathematical domains](evidence/proofs.md#mathematical-domains).

## Collection indices

Collection elements, keys and values support constant bounds and
expressions over earlier integral binders, including distinct applications
of one family in a map. In `@Map<unsigned, @Seq<Below<n>>>`, both lookup
binders preserve the declaration denoted by `n`. The bound must be defined
and satisfy its parameter type even for an empty collection (DEP-006,
DEP-009, CXXTYPE-015).

Arithmetic, comparisons, Boolean and bitwise operators, shifts, conversions
and conditional expressions use the ordinary VIR definedness checks.
Explicit narrowing preserves the intermediate value. Implicit loss at the
index boundary is refused. Replay checks operation tags, operands, widths
and binder positions. An earlier total `pure` definition may be a free
function or a static member. Guarded definitions require proofs at the
selected calls. A verified caller can use a callee's postcondition to
establish its dependent result. Functions characterized solely by their
contracts remain restricted to the clauses specified in SPECEXPR-006.

| Collection index operation                                                      | Status        | Regression                                                                                               |
| ------------------------------------------------------------------------------- | ------------- | -------------------------------------------------------------------------------------------------------- |
| Explicit integral conversions, promotions and shifts                            | `IMPLEMENTED` | `e2e_integer_domains`, `negative_integer_domains_adversarial`                                            |
| Pure scalar expressions, including unguarded verified calls                     | `IMPLEMENTED` | `collection_bound_calls.cpp`, `negative_integer_domains_adversarial`                                     |
| Selected guarded scalar calls, refined arguments and dependent results          | `IMPLEMENTED` | `e2e_dependent_applications`, `negative_integer_domains_adversarial`, `unit_vir_archive_test`            |
| Contract-characterized bounds at fixed clause arguments                         | `IMPLEMENTED` | `e2e_dependent_applications`, `unit_quantified_propositions_test`, `negative_characterized_applications` |
| Guard checks before folding constant indices and alias defaults                 | `IMPLEMENTED` | `negative_integer_domains_adversarial`, `e2e_refinement_index_resolution`                                |
| Quantifier positions in postconditions, function invariants and entry snapshots | `IMPLEMENTED` | `e2e_integer_domains`, `negative_quantified_propositions`                                                |
| Predecessor and zero-arm positions in induction                                 | `IMPLEMENTED` | `e2e_integer_domains`, `negative_quantified_propositions`                                                |

[Collection observations](evidence/proofs.md#collection-observations)
cover mathematical values. [Standard library models](#standard-library-verification-status)
cover the runtime containers.

# Termination status

| Capability                    | Status        |
| ----------------------------- | ------------- |
| Recursive calls with measures | `IMPLEMENTED` |
| Explicit `decreases` clauses  | `IMPLEMENTED` |
| Well-founded recursion        | `IMPLEMENTED` |
| Termination checker           | `IMPLEMENTED` |
| Mutual recursion policy       | `IMPLEMENTED` |
| Termination diagnostics       | `IMPLEMENTED` |
| Nontermination isolation      | `IMPLEMENTED` |

Recursive calls and continuing loop paths must decrease their declared
unsigned or natural measures, lexicographically for lists. Totality also
requires termination of dependencies. See [measures and partial correctness](evidence/control-flow.md#termination-and-totality).

# C++ safety status

These rows cover modeled operations in verified bodies, the scope of
[the G10 safety gate](evidence/v1.md#v1-closure-c-safety-semantics-g10).
[Safety obligations and regression tests](evidence/storage.md#safety-obligations)
describe what each check establishes.

| Capability                            | Status        | Checked in the verified subset                                             |
| ------------------------------------- | ------------- | -------------------------------------------------------------------------- |
| Signed-overflow reasoning             | `IMPLEMENTED` | Representability after promotion, including signed minimum divided by −1   |
| Division-by-zero reasoning            | `IMPLEMENTED` | Nonzero divisors for both division and remainder                           |
| Shift validity                        | `IMPLEMENTED` | Count, promoted operands and language-mode rules                           |
| Bounds checking                       | `IMPLEMENTED` | Array, capability region and container extents                             |
| Nullability reasoning                 | `IMPLEMENTED` | Null observations, guarded grants and literal null arguments               |
| Object lifetime model                 | `IMPLEMENTED` | Tracked locals, temporaries, live owners and container storage generations |
| Reference validity                    | `IMPLEMENTED` | Binding, selected elements, supported return sources and invalidation      |
| Pointer arithmetic                    | `IMPLEMENTED` | Built-in subscripts and dereferenced sums in either operand order          |
| Pointer provenance                    | `IMPLEMENTED` | Original array or pointer root, version, extent and access grant           |
| Aliasing                              | `IMPLEMENTED` | Shared versions and invalidation of possibly overlapping storage           |
| Move semantics                        | `IMPLEMENTED` | Memberwise moves, owner transfer and sequence invalidation                 |
| Destruction                           | `IMPLEMENTED` | Preconditions and order at modeled scope exits and during unwinding        |
| Uninitialized reads                   | `IMPLEMENTED` | Definite assignment along every evaluated path                             |
| Cast validity                         | `IMPLEMENTED` | Selected conversions, same-type reference identity and checked class casts |
| Data race reasoning                   | `IMPLEMENTED` | Confinement of thread-local state and exclusion of unmodeled interference  |
| Implementation of C++ safety analysis | `IMPLEMENTED` | Definedness obligations and rejection of unsupported operations            |

A pointer offset still needs the original access grant. The verifier
rejects a one-past dereference and cannot establish general provenance
through arbitrary pointer computations or storage reuse. The data race
check establishes confinement for supported thread-local accesses.
[Shared-memory concurrency](#concurrency-status), including synchronization
and atomic ordering, remains outside the verified subset. Ordinary C++
outside verified bodies has no such safety guarantee.

# Memory model status

| Capability                     | Status        |
| ------------------------------ | ------------- |
| Lifetime model                 | `PARTIAL`     |
| Ownership model                | `SPECIFIED`   |
| Borrowing/equivalent reasoning | `SPECIFIED`   |
| Aliasing rules                 | `IMPLEMENTED` |
| Pointer provenance             | `SPECIFIED`   |
| Mutation model                 | `IMPLEMENTED` |
| Move semantics                 | `SPECIFIED`   |
| Destructor semantics           | `SPECIFIED`   |
| Standard container models      | `PARTIAL`     |
| Memory verifier                | `PARTIAL`     |
| Capabilities under a null test | `IMPLEMENTED` |
| Bit-fields                     | `IMPLEMENTED` |
| Resource calculus (RFC 0031)   | `PROTOTYPE`   |
| Resource intrinsics (RFC 0031) | `SPECIFIED`   |
| Profile and claim (RFC 0031)   | `PARTIAL`     |
| Library models (RFC 0031)      | `SPECIFIED`   |
| Modeled program of a body      | `PARTIAL`     |

[Access and invalidation checks](evidence/storage.md) cover modeled
capabilities, array bounds and container generations. A null test alone
grants no access. General ownership, provenance and lifetime verification
remain open. The broader [memory profile](evidence/storage.md#memory-safety-profile)
has separate requirements.

# Machine arithmetic status

| Capability                       | Status        |
| -------------------------------- | ------------- |
| Mathematical integer distinction | `IMPLEMENTED` |
| Fixed-width integer semantics    | `IMPLEMENTED` |
| Unsigned `+` `-` `*` (modular)   | `IMPLEMENTED` |
| Order reasoning (linear)         | `IMPLEMENTED` |
| Signed `+` `-` `*` and unary `-` | `IMPLEMENTED` |
| Division, remainder              | `IMPLEMENTED` |
| Integral conversions             | `IMPLEMENTED` |
| Shifts, bitwise operators        | `IMPLEMENTED` |
| Checked arithmetic               | `IMPLEMENTED` |
| Checked arithmetic builtins      | `IMPLEMENTED` |
| Wrapping arithmetic              | `IMPLEMENTED` |
| Saturating arithmetic            | `IMPLEMENTED` |
| Big integer proof domain         | `IMPLEMENTED` |
| Bitvector solver integration     | `IMPLEMENTED` |
| Overflow diagnostics             | `IMPLEMENTED` |
| Floating point (binary32/64)     | `IMPLEMENTED` |

[Arithmetic coverage](evidence/arithmetic.md) depends on the operand
types, language mode and definedness conditions. The bitvector decision
procedure searches up to eight independent input bits and fewer than
4,096 proposition nodes. Floating-point support excludes `long double`
and floating environment access.

# Verified C++ subset status

| Capability                             | Status        |
| -------------------------------------- | ------------- |
| Explicit V1 verified subset (RFC 0022) | `IMPLEMENTED` |
| Annex X constructs verified in a body  | `IMPLEMENTED` |

The [Annex X manifest](../tests/fixtures/subset/manifest.tsv) classifies
151 constructs. The [subset tests](evidence/storage.md#annex-x-and-refused-programs)
exercise a verified form and a refused twin for each of the 151 constructs.
The scope follows RFC 0022. It includes confined scalar lifetimes,
coroutines with immediate resumption and named modules with explicit
verification interfaces. Other uses still require a matching semantic model.

# Unsafe and trusted boundary status

| Capability                             | Status        |
| -------------------------------------- | ------------- |
| `unsafe` syntax                        | `IMPLEMENTED` |
| `trusted law`                          | `IMPLEMENTED` |
| Trusted memory propositions            | `IMPLEMENTED` |
| Unsafe-to-verified transition rules    | `IMPLEMENTED` |
| Unsafe dependency reporting            | `IMPLEMENTED` |
| Trust propagation                      | `IMPLEMENTED` |
| Assumption closure                     | `IMPLEMENTED` |
| Trust reporting (closures, categories) | `IMPLEMENTED` |
| Trust report output (text and JSON)    | `IMPLEMENTED` |

[Trusted memory propositions](evidence/boundaries.md#trusted-memory-propositions)
cover declarations and explicit entry requests in verified free functions
(TRUSTED-010). Requests bind named by-value parameters. Nested use sites
remain proposed in RFC 0038. Memory safety profiles and standalone proof
evidence export reject requests.

Reports distinguish `PROVEN`, `TRUSTED`, `RUNTIME-CHECKED`, `UNSAFE`,
`UNVERIFIED` and `UNRESOLVED`. A proven claim can depend on named
assumptions. See [trusted premises and unsafe dependencies](evidence/boundaries.md)
and [TRUST.md](TRUST.md).

# FFI status

The [Linux x86-64 integration profile](CI.md#c-integration-release-check)
checks each boundary within the scope shown here.

| Boundary                     | Status        | Tested scope                                                                                                         | Sample checks                                                                                       |
| ---------------------------- | ------------- | -------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------- |
| C                            | `IMPLEMENTED` | [C90 through C23](evidence/cpp.md#interoperability), static and shared ELF libraries, structs, buffers and callbacks | `e2e_c_interop`, `negative_c_interop`, `e2e_native_interop`, `e2e_erased_headers`                   |
| Objective-C++                | `IMPLEMENTED` | Checked C++ regions, native programs and ELF libraries with GNU libobjc                                              | `e2e_objective_cpp_programs`, `e2e_objective_cpp_libraries`, `negative_objective_c_in_checked_code` |
| Objective-C++ file selection | `IMPLEMENTED` | Clang suffixes, language flags and interface modes                                                                   | `unit_driver_languages_test`, `negative_objective_cpp_interfaces`                                   |
| Objective-C++ region erasure | `IMPLEMENTED` | Native messages, ARC and C linkage                                                                                   | `e2e_objective_cpp`, `e2e_objective_cpp_arc`, `e2e_objective_cpp_c_linkage`                         |
| JNI                          | `IMPLEMENTED` | Generated headers and JVM calls under `-Xcheck:jni`                                                                  | `e2e_jni`                                                                                           |
| N-API                        | `IMPLEMENTED` | Node-API v8 callbacks and invalid arguments                                                                          | `e2e_napi`                                                                                          |
| WASM imports/exports         | `IMPLEMENTED` | Freestanding wasm32 module and host calls                                                                            | `e2e_wasm`, `e2e_wasm_runtime`                                                                      |
| Inline assembly              | `IMPLEMENTED` | GNU operands, clobbers and rejection of unmodeled jumps                                                              | `e2e_ffi_platform`, `negative_cross_tu`                                                             |
| OS APIs                      | `IMPLEMENTED` | POSIX reads, error paths and output buffer effects                                                                   | `e2e_ffi_platform`                                                                                  |
| Verified FFI contract format | `IMPLEMENTED` | Versioned C17 and C++20 scalar prototypes and contracts                                                              | `e2e_ffi_contracts`                                                                                 |
| FFI contract checker         | `IMPLEMENTED` | Signature matching, proof replay, object and shared library reproduction                                             | `e2e_ffi_contracts`                                                                                 |

C exports preserve native linkage. The [supported Objective-C++ profile](evidence/cpp.md#interoperability)
uses Clang 22, C++17, C++20, C++23 or C++26 and GNU libobjc on Linux x86-64.
Under FFI-013 only C++L regions are checked. Objective-C methods, ARC
and native callers remain outside the proof. Apple release checks remain open in the
[platform matrix](evidence/1.2.0.md#rfc-0032-acceptance-matrix).
[JNI, Node-API v8 and wasm32](evidence/cpp.md#jni-node-api-and-webassembly)
use ordinary runtime interfaces. Foreign callers, handles and host
implementations remain unchecked.

[Inline assembly and OS APIs](evidence/cpp.md#assembly-os-calls-and-ffi-contracts)
are native boundaries on Linux x86-64. The verifier tracks unsafe
effects and checks the wrapper's guarantees. The [FFI contract format
and checker](../tools/cppl-vir/README.md#check-an-ffi-contract) cover
the C17 and C++20 scalar source adapters. They match prototypes and
contracts, replay evidence and reproduce the object and optional Linux
shared library. Runtime loading and caller preconditions remain unchecked.

# Proof erasure status

| Capability                       | Status        |
| -------------------------------- | ------------- |
| Proof erasure model              | `IMPLEMENTED` |
| Ghost erasure model              | `IMPLEMENTED` |
| Dependent argument erasure       | `IMPLEMENTED` |
| Erasure implementation           | `IMPLEMENTED` |
| Runtime-equivalence tests        | `IMPLEMENTED` |
| ABI-equivalence tests            | `IMPLEMENTED` |
| Scalar erasure certificate       | `IMPLEMENTED` |
| Formal erasure correctness proof | `IMPLEMENTED` |
| Erased shared headers            | `IMPLEMENTED` |

The [erasure theorem](evidence/boundaries.md#erasure-theorem-and-source-projection)
assumes resolved contextual syntax and a fixed C++ observation relation.
A unit with mathematical declarations is certified from the text as
written, with each replaced declaration and its fragment checked.
[Equivalence tests](evidence/boundaries.md#erasure-validator-and-equivalence-tests)
cover native output on the tested profile. The frontend, Clang and
machine code remain outside the theorem.

# Runtime status

| Runtime feature                  | Status        |
| -------------------------------- | ------------- |
| Dedicated proof VM               | `NOT PLANNED` |
| Runtime theorem checker          | `NOT PLANNED` |
| Mandatory C++L garbage collector | `NOT PLANNED` |
| Mandatory alternate runtime      | `NOT PLANNED` |
| Runtime refinement validation    | `IMPLEMENTED` |
| Ordinary C++ execution           | `IMPLEMENTED` |
| Clang/LLVM native output         | `IMPLEMENTED` |

See [native execution](evidence/boundaries.md#runtime-and-explicit-validation)
and [validation lookup, erasure and site reporting](evidence/refinements.md#runtime-validation).

# Automation status

| Capability                       | Status        |
| -------------------------------- | ------------- |
| Definitional-equality strategy   | `IMPLEMENTED` |
| Automatic Law proofs             | `IMPLEMENTED` |
| Simplification                   | `IMPLEMENTED` |
| Rewriting                        | `IMPLEMENTED` |
| Arithmetic automation            | `IMPLEMENTED` |
| Contradiction solving            | `IMPLEMENTED` |
| Induction tactic                 | `IMPLEMENTED` |
| Built-in integer SMT search      | `IMPLEMENTED` |
| cvc5 integration                 | `NOT STARTED` |
| Z3 integration                   | `NOT STARTED` |
| Proof certificates               | `IMPLEMENTED` |
| Independent certificate checking | `IMPLEMENTED` |
| Counterexample extraction        | `IMPLEMENTED` |

[Automation](evidence/automation.md) proposes evidence for kernel
checking. Bounded search can leave a true claim unresolved.

# AI integration status

| Capability                   | Status        |
| ---------------------------- | ------------- |
| AI-oriented proof workflow   | `SPECIFIED`   |
| Structured proof goals       | `IMPLEMENTED` |
| Machine-readable diagnostics | `IMPLEMENTED` |
| Counterexample feedback      | `IMPLEMENTED` |
| AI-generated proof checking  | `SPECIFIED`   |
| AI as trusted authority      | `NOT PLANNED` |

[Diagnostics and counterexamples](evidence/automation.md#diagnostics-and-reported-goals)
are available to external authors. Clients control edits and retries. AI output has no proof authority.

# Developer tooling status

| Tool                                  | Status        |
| ------------------------------------- | ------------- |
| Clang-compatible driver               | `PROTOTYPE`   |
| `cppl build`                          | `PROTOTYPE`   |
| `cppl check`                          | `PROTOTYPE`   |
| `cppl prove`                          | `PROTOTYPE`   |
| `cppl explain`                        | `PROTOTYPE`   |
| `cppl trust-report`                   | `IMPLEMENTED` |
| LSP: sync and diagnostics             | `IMPLEMENTED` |
| LSP/CLI: canonical clause formatting  | `PROTOTYPE`   |
| LSP: case completion and hover        | `PROTOTYPE`   |
| LSP: C++ and C++L completion          | `PROTOTYPE`   |
| LSP: signature help                   | `PROTOTYPE`   |
| LSP: hover over C++ and C++L names    | `PROTOTYPE`   |
| LSP: verification status in editors   | `PROTOTYPE`   |
| LSP: code actions                     | `PROTOTYPE`   |
| LSP: semantic tokens (all names)      | `PROTOTYPE`   |
| LSP: definition and declaration       | `PROTOTYPE`   |
| LSP: references and highlights        | `PROTOTYPE`   |
| LSP: document outline                 | `PROTOTYPE`   |
| LSP: folding and selection ranges     | `PROTOTYPE`   |
| LSP: build flags (compile_commands)   | `PROTOTYPE`   |
| LSP: imported verification interfaces | `PROTOTYPE`   |
| LSP: inlay hints                      | `PROTOTYPE`   |
| LSP: background compiles, cancel      | `PROTOTYPE`   |
| LSP: workspace index and symbols      | `PROTOTYPE`   |
| LSP: rename                           | `PROTOTYPE`   |
| IDE proof goals                       | `PROTOTYPE`   |
| Proof navigation                      | `PROTOTYPE`   |
| Counterexample UI                     | `PROTOTYPE`   |
| Structured diagnostics                | `IMPLEMENTED` |
| Installed package and archive         | `PARTIAL`     |

See [driver, editor and installation coverage](evidence/tooling.md)
for the supported operations and their limits.

# Standard library verification status

The status of each row applies to the tested subset in the last column.
Proofs using library summaries depend on the assumptions in `TRUST.md`.
The broader targets for complete implementations in COVERAGE-081 through
COVERAGE-096 remain open, as does independent verification of the library
implementations themselves.

| Area                       | Status        | Tested subset                                                                       |
| -------------------------- | ------------- | ----------------------------------------------------------------------------------- |
| Primitive types            | `IMPLEMENTED` | Integer comparisons, representability, unsigned bit queries and floating predicates |
| `std::array`               | `IMPLEMENTED` | Fixed products, element places, bounds and whole-array reads                        |
| `std::span`                | `IMPLEMENTED` | Dynamic extent, capabilities and view invalidation                                  |
| `std::optional`            | `IMPLEMENTED` | Engagement, payload access and updates, comparisons and `value_or`                  |
| `std::variant`             | `IMPLEMENTED` | Indexed alternatives, valueless state, payload access and updates, comparisons      |
| `std::expected`            | `IMPLEMENTED` | Value and error states, guarded access, updates, comparisons and fallbacks          |
| `std::vector`              | `IMPLEMENTED` | Length, element access, mutations and storage generations                           |
| `std::string`              | `IMPLEMENTED` | Length, character access, mutations and storage generations                         |
| Smart pointers             | `IMPLEMENTED` | Closed groups of local unique, shared and weak handles to scalars                   |
| Standard algorithms        | `IMPLEMENTED` | Numeric selection, midpoint and whole-array algorithms with default comparisons     |
| libc++ specification layer | `IMPLEMENTED` | Release and ABI binding for public summaries and imported dependencies              |

[Model coverage](evidence/library.md) includes invalidation, storage
generations and negative tests.

# Concurrency status

| Capability                          | Status        |
| ----------------------------------- | ------------- |
| Sequential semantics                | `SPECIFIED`   |
| Thread model                        | `NOT STARTED` |
| Atomic model                        | `NOT STARTED` |
| Memory-order reasoning              | `NOT STARTED` |
| Race-freedom proofs                 | `NOT STARTED` |
| Concurrent invariants               | `NOT STARTED` |
| Verified synchronization primitives | `NOT STARTED` |

A verified body that uses a thread, an atomic object or operation, a mutex or
lock, a condition variable, a latch, a semaphore, a barrier, a future or a
promise is refused by name at the use, reached or not (`SPEC.md` CONCUR-003,
`negative_concurrency`). Ordinary threads around verified calls keep their C++
behavior, and an unsafe block may perform an atomic operation without making a
proof fact of it (`e2e_concurrency`).

# Proof caching status

| Capability                            | Status        | Scope                                                                                                                                             |
| ------------------------------------- | ------------- | ------------------------------------------------------------------------------------------------------------------------------------------------- |
| Incremental verification architecture | `IMPLEMENTED` | Local Ninja builds schedule changed units and consumers of their interfaces. Every scheduled compile regenerates obligations and checks evidence. |
| Proof dependency graph                | `IMPLEMENTED` | Source locations, unit-local VIR IDs, claim and interface dependencies, checked evidence and transitive definitions in trust reports.             |
| Content-addressed proof cache         | `IMPLEMENTED` | Canonical proof-search entries in a directory or in memory for one command.                                                                       |
| Semantic invalidation                 | `IMPLEMENTED` | Search questions, their dependencies and verifier identity (TCB-CACHE-007).                                                                       |
| Deterministic proof artifacts         | `IMPLEMENTED` | Canonical evidence for the proof selected.                                                                                                        |
| Cross-build proof reuse               | `IMPLEMENTED` | Local directory shared across compatible builds, with each candidate rechecked.                                                                   |

[Cache and incremental build tests](evidence/tooling.md#proof-cache)
require each reused proof candidate to pass the kernel for the current goal.

# Trust model status

| Capability                  | Status        |
| --------------------------- | ------------- |
| Explicit TCB model          | `IMPLEMENTED` |
| Small-kernel architecture   | `IMPLEMENTED` |
| Hidden axioms forbidden     | `IMPLEMENTED` |
| Trust transitivity          | `IMPLEMENTED` |
| Solver trust reporting      | `IMPLEMENTED` |
| FFI trust reporting         | `IMPLEMENTED` |
| Per-Law assumption closure  | `IMPLEMENTED` |
| Trust-report implementation | `IMPLEMENTED` |

[Trust reports](evidence/boundaries.md#trust-reporting) separate logical,
correspondence, runtime, artifact reuse and reporting dependencies.
See [TRUST.md](TRUST.md) for the full inventory.

# Security status

| Capability                                           | Status        |
| ---------------------------------------------------- | ------------- |
| Proof-soundness issues classified as security issues | `SPECIFIED`   |
| Responsible disclosure policy                        | `SPECIFIED`   |
| Kernel fuzzing                                       | `IMPLEMENTED` |
| Parser fuzzing                                       | `IMPLEMENTED` |
| Proof-certificate fuzzing                            | `IMPLEMENTED` |
| Erasure fuzzing                                      | `IMPLEMENTED` |
| Reproducible release metadata                        | `IMPLEMENTED` |

Released 1.1.0 has known soundness defects. See the [affected constructs
and regression tests](../CHANGELOG.md#fixes) and [security policy](../SECURITY.md).

See [fuzz targets](evidence/boundaries.md#fuzzing),
[release metadata](evidence/boundaries.md#release-metadata)
and [packaging measurements](evidence/1.2.0.md#reproducible-packaging).

# Documentation status

| Document                                          | Status      |
| ------------------------------------------------- | ----------- |
| [`README.md`](../README.md)                       | `SPECIFIED` |
| [`SPEC.md`](SPEC.md)                              | `SPECIFIED` |
| [`GRAMMAR.md`](GRAMMAR.md)                        | `SPECIFIED` |
| [`DESIGN.md`](DESIGN.md)                          | `SPECIFIED` |
| [`FOUNDATIONS.md`](FOUNDATIONS.md)                | `SPECIFIED` |
| [`TRUST.md`](TRUST.md)                            | `SPECIFIED` |
| [`ACKNOWLEDGEMENTS.md`](../ACKNOWLEDGEMENTS.md)   | `SPECIFIED` |
| [`ROADMAP.md`](ROADMAP.md)                        | `SPECIFIED` |
| [`COMPATIBILITY.md`](COMPATIBILITY.md)            | `SPECIFIED` |
| [`SECURITY.md`](../SECURITY.md)                   | `SPECIFIED` |
| [`CONTRIBUTING.md`](../CONTRIBUTING.md)           | `SPECIFIED` |
| [`STATUS.md`](STATUS.md)                          | `SPECIFIED` |
| [RFC process](rfcs/README.md)                     | `SPECIFIED` |
| [Formal semantics reference](FORMAL_SEMANTICS.md) | `SPECIFIED` |
| [C++ memory-model reference](MEMORY_MODEL.md)     | `SPECIFIED` |
| [Kernel reference](KERNEL.md)                     | `SPECIFIED` |
| [Erasure reference](ERASURE.md)                   | `SPECIFIED` |

# V1 target

RFC 0022 defines the [verified subset](#verified-c-subset-status) for V1.
Unsupported C++ can run as ordinary code outside verified regions.

# V1 closure

The [V1 gates](ROADMAP.md#v1-release-gates) concern 1.0.0. Their evidence
covers the subset defined for that release. A met gate can therefore
coexist with incomplete coverage of a broader feature in 1.2.0.

| Gate                                                                   | What it covers                                            | Status        | Met                                             |
| ---------------------------------------------------------------------- | --------------------------------------------------------- | ------------- | ----------------------------------------------- |
| [G1](evidence/v1.md#v1-closure-syntax-g1)                              | C++L syntax                                               | `IMPLEMENTED` | yes                                             |
| [G2](evidence/v1.md#v1-closure-laws-and-kernel-checked-proofs-g2)      | Laws and kernel-checked proofs                            | `IMPLEMENTED` | yes                                             |
| [G3](evidence/v1.md#v1-closure-dependent-and-indexed-relationships-g3) | Dependent and indexed relationships                       | `IMPLEMENTED` | yes                                             |
| [G4](evidence/v1.md#v1-closure-refinement-types-g4)                    | Refinement types, static and runtime-checked construction | `IMPLEMENTED` | yes                                             |
| [G5](evidence/v1.md#v1-closure-equality-g5)                            | Equality                                                  | `IMPLEMENTED` | yes                                             |
| [G6](evidence/v1.md#v1-closure-induction-g6)                           | Induction                                                 | `IMPLEMENTED` | yes                                             |
| [G7](evidence/v1.md#v1-closure-termination-g7)                         | Termination                                               | `IMPLEMENTED` | yes                                             |
| [G8](evidence/v1.md#v1-closure-contracts-g8)                           | Contracts, within and across translation units            | `IMPLEMENTED` | yes                                             |
| [G9](evidence/v1.md#v1-closure-unsafe-and-trusted-boundaries-g9)       | Explicit unsafe and trusted boundaries                    | `IMPLEMENTED` | yes                                             |
| [G10](evidence/v1.md#v1-closure-c-safety-semantics-g10)                | C++ safety semantics of the verified subset               | `IMPLEMENTED` | yes                                             |
| [G11](evidence/v1.md#v1-closure-proof-erasure-and-native-output-g11)   | Proof erasure and native output                           | `IMPLEMENTED` | yes                                             |
| [G12](evidence/v1.md#v1-closure-trust-reporting-g12)                   | Trust reporting                                           | `IMPLEMENTED` | yes                                             |
| [G13](evidence/v1.md#v1-closure-kernel-assurance-mechanized-model-g13) | Kernel assurance: mechanized model                        | `IMPLEMENTED` | yes                                             |
| [G14](evidence/v1.md#v1-closure-adversarial-testing-g14)               | Kernel and verifier assurance: adversarial testing        | `IMPLEMENTED` | yes                                             |
| [G15](evidence/v1.md#v1-closure-correspondence-tcb-g15)                | Correspondence TCB                                        | `IMPLEMENTED` | yes                                             |
| [G16](evidence/v1.md#v1-closure-artifact-provenance-g16)               | Artifact provenance                                       | `IMPLEMENTED` | yes                                             |
| [G17](#v1-closure-stability-g17)                                       | Stability of the specification and the proof system       | `IMPLEMENTED` | yes                                             |
| [G18](evidence/v1.md#v1-closure-delivery)                              | Delivery: platforms, ABI and release                      | `IMPLEMENTED` | when `release.yml` attests the `v1.0.0` archive |

## V1 closure: stability (G17)

G17 applies to released versions. The [specification](SPEC.md) and
[grammar](GRAMMAR.md) for unreleased C++L 1.2.0 are drafts. Both can change
without a version bump. Kernel changes retain the semantic review and
versioning requirements of `KERNEL.md` 18.

The current calculus versions are `cppl-kernel-0.18.0` and
`cppl-core-0.18.0`. The compiler reads interface format 6 and checks
`cppl-verification-29` (TUBOUND-005, TUBOUND-013).
The [release checks](CI.md) require the specification and grammar
digests here when a version is frozen.

## V1 closure: delivery

The [tested platform and release profiles](evidence/v1.md#tested-platform)
cover Linux x86-64. The release candidate passed build, test and
installation. Publishing an archive also requires attestation by the
signed-tag workflow. The [ABI scope](evidence/v1.md#abi) is limited to
the selected Clang toolchain.
