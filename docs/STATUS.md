# C++L Status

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
| `NOT PLANNED` | Outside the implementation plan. |

# Promotion rules

Executable work qualifies as `PROTOTYPE`. A working implementation with
required behavior missing is `PARTIAL`. Promotion to `IMPLEMENTED` requires
the defined semantics, passing positive and negative tests, regression
coverage, adequate diagnostics and documented trust impact. Promotion to
`VERIFIED` also requires the component's formal or equivalence checks.
A demonstration, a solver result or a successful compilation alone cannot
justify either promotion.

# Current milestone

C++L 1.2.0 targets the [mathematical foundation](ROADMAP.md#120---production-ready-mathematical-foundation).
The current compiler checks Laws and function contracts in the supported
subset, erases proof constructs and uses Clang for native compilation.
The [end-to-end tests](evidence/control-flow.md) include both accepted
and refused programs. The [V1 release record](#v1-closure) covers a narrower
set of guarantees.

# 1.2.0 release criteria

No release candidate has completed these gates. The [development measurements](evidence/1.2.0.md)
identify the builds used for individual checks.

| Group | Current limit or remaining evidence |
| --- | --- |
| Production readiness | Release candidate selection and maintainer review of the kernel are open. |
| Semantic completeness | The [grammar inventory](#grammar-coverage) is checked. Review against all mandatory specification rules remains open. |
| M5 and M6 | `IMPLEMENTED`. Repeat the [integrated replay checks](evidence/m5-m6.md) on the release commit. |
| M7 | `PARTIAL`. [Native refinement](#native-kernel-refinement-m7) still requires universal correspondence and release validation. |
| Mechanical verification in Rocq | `PARTIAL`. The [model proofs](evidence/kernel.md#mathematical-model) require a release audit. |
| Regression and adversarial tests | A full mutation run reported survivors and build errors. A clean full run is outstanding. |
| Compatibility, ABI and interoperability | Exported verified functions have declaration checks (TCB-ABI-001). The [RFC 0032 matrix](evidence/1.2.0.md#rfc-0032-acceptance-matrix) needs macOS and iOS execution. |
| Performance | [Development measurements](evidence/1.2.0.md#compile-time-and-memory) are available. Comparison with an earlier release remains open. |
| Diagnostics and reproducibility | The release record is open. |
| External validation | [One small project](evidence/1.2.0.md#validation-on-an-external-project) has been checked. Larger projects remain open. |

# What C++L does not currently claim

Until implementation reaches the appropriate status, C++L does **not** claim:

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

Documentation of a feature is not evidence that the feature has been implemented.

# Core language status

| Capability                    | Status        |
| ----------------------------- | ------------- |
| C++L language mission         | `IMPLEMENTED` |
| Genuine C++ superset model    | `IMPLEMENTED` |
| `law` declarations            | `IMPLEMENTED` |
| Mathematical Law schemas | `PARTIAL`. [RFC 0050](rfcs/0050-typed-law-replay.md) covers structural proofs, typed quantifier instances, lambdas, dependent calls and pairs, transport, helpers, constructor matches, scalar quotients, Euclidean congruence and `exact` reuse across matching interfaces. [RFC 0051](rfcs/0051-family-and-structure-telescopes.md) covers ordered parameters, explicit levels and checked dictionary equations. [RFC 0052](rfcs/0052-finite-index-domains.md) covers finite domains and guarded witnesses. [RFC 0053](rfcs/0053-parametric-collections.md) covers rigid sequences, reflected keys and multiplicities. [RFC 0049](rfcs/0049-parametric-laws.md) also supports first-order projections. See the [acceptance matrix](evidence/typed-laws.md) for remaining correspondence checks. |
| rejection of Law `ensures`    | `IMPLEMENTED` |
| `proves` clauses              | `IMPLEMENTED` |
| proof declarations            | `IMPLEMENTED` |
| scoped proof references       | `IMPLEMENTED` |
| proof identifier keywords     | `IMPLEMENTED` |
| `refl` / `exact` / `apply`    | `IMPLEMENTED` |
| proof instantiation `q(t)`    | `IMPLEMENTED` |
| `expects` clauses on laws     | `IMPLEMENTED` |
| `assume`                      | `IMPLEMENTED` |
| `rewrite`                     | `IMPLEMENTED` |
| `contradiction`               | `IMPLEMENTED` |
| multi-statement proof bodies  | `IMPLEMENTED` |
| proof `let`                   | `IMPLEMENTED` |
| proof case analysis `cases`   | `IMPLEMENTED` |
| case splits in verified code  | `IMPLEMENTED` |
| proposition types             | `IMPLEMENTED` |
| explicit `Eq<T>` propositions | `IMPLEMENTED` |
| direct proposition proofs     | `IMPLEMENTED` |
| universal quantification      | `IMPLEMENTED` |
| implication                   | `IMPLEMENTED` |
| conjunction                   | `IMPLEMENTED` |
| logical equivalence           | `IMPLEMENTED` |
| disjunction                   | `IMPLEMENTED` |
| existential quantification    | `IMPLEMENTED` |
| dependent types               | `IMPLEMENTED` |
| symbolic refinement indices   | `IMPLEMENTED` |
| indexed collection membership | `IMPLEMENTED` |
| refinement types              | `IMPLEMENTED` |
| algebraic data types          | `NOT PLANNED` |
| runtime pattern matching      | `NOT PLANNED` |
| impossible-state elimination  | `IMPLEMENTED` |
| impossible runtime paths      | `IMPLEMENTED` |
| definitional equality         | `IMPLEMENTED` |
| propositional equality        | `IMPLEMENTED` |
| normalization                 | `IMPLEMENTED` |
| `induction`                   | `IMPLEMENTED` |
| well-founded recursion        | `IMPLEMENTED` |
| termination checking          | `IMPLEMENTED` |
| `expects` on functions        | `IMPLEMENTED` |
| `ensures` on functions        | `IMPLEMENTED` |
| `old(e)` entry values         | `IMPLEMENTED` |
| `pure`                        | `IMPLEMENTED` |
| `verified`                    | `IMPLEMENTED` |
| verified-call composition     | `IMPLEMENTED` |
| path-sensitive `if`/`else`    | `IMPLEMENTED` |
| integer comparison predicates | `IMPLEMENTED` |
| locals and assignments        | `IMPLEMENTED` |
| `invariant` on loops          | `IMPLEMENTED` |
| partial-correctness contracts | `IMPLEMENTED` |
| `ghost`                       | `IMPLEMENTED` |
| `unsafe`                      | `IMPLEMENTED` |
| `trusted`                     | `IMPLEMENTED` |
| `decreases`                   | `IMPLEMENTED` |
| proof erasure                 | `IMPLEMENTED` |

The mission row covers the pipeline from Laws to native output for the
supported subset. The ledger and cross-feature tests exercise that pipeline
across translation units, including the refused counterparts
(`e2e_integration_ledger`, `negative_integration_ledger`, `e2e_cross_feature`,
`negative_cross_feature`). The release criteria are tracked separately.

See [contextual names](evidence/cpp.md#contextual-words-and-names) and
[proof declarations and quantifiers](evidence/proofs.md).

# Grammar coverage

| Check | Status | Regression |
| --- | --- | --- |
| EBNF inventory and stage mappings | `IMPLEMENTED` | `architecture_grammar_coverage` |
| Rule citations in the suites linked to each production | `IMPLEMENTED` | `architecture_grammar_coverage` |
| Registered regression citations for core rules | `IMPLEMENTED` | `architecture_grammar_coverage` |

The [production matrix](agent/GRAMMAR_COVERAGE.tsv) links 49 productions
to 97 registered suites, including eight productions for the memory profile.
Each linked suite must cite a rule for that production, and every listed
rule needs a citation in a linked suite. The core audit checks regression
citations for all 346 rules in sections 5–24 of the draft specification.
These checks establish traceability. Semantic completeness remains open.

# Proof system status

| Capability                           | Status        |
| ------------------------------------ | ------------- |
| Core proof calculus                  | `IMPLEMENTED` |
| Propositions-as-types model          | `IMPLEMENTED` |
| Trusted proof kernel architecture    | `IMPLEMENTED` |
| Kernel implementation                | `IMPLEMENTED` |
| Proof-term representation            | `IMPLEMENTED` |
| Proof-term binary/serialized format  | `IMPLEMENTED` |
| Equality checking                    | `IMPLEMENTED` |
| Substitution                         | `IMPLEMENTED` |
| Dependent application of type families | `IMPLEMENTED` |
| Universal introduction               | `IMPLEMENTED` |
| Universal elimination                | `IMPLEMENTED` |
| Implication introduction             | `IMPLEMENTED` |
| Implication elimination              | `IMPLEMENTED` |
| Hypothesis context                   | `IMPLEMENTED` |
| Equality substitution (rewriting)    | `IMPLEMENTED` |
| Conditional elimination              | `IMPLEMENTED` |
| Machine-arithmetic normal form       | `IMPLEMENTED` |
| Linear arithmetic (certificates)     | `IMPLEMENTED` |
| Conjunction introduction/elimination | `IMPLEMENTED` |
| Disjunction introduction/elimination | `IMPLEMENTED` |
| Falsity elimination                  | `IMPLEMENTED` |
| Existential introduction/elimination | `IMPLEMENTED` |
| Induction checking                   | `IMPLEMENTED` |
| Dedicated refinement kernel rules    | `NOT PLANNED` |
| Normalization engine                 | `IMPLEMENTED` |
| Kernel termination checker (recursive kernel definitions) | `IMPLEMENTED` |
| Serialized proof certificate format  | `IMPLEMENTED` |
| Kernel fuzzing (in-suite, structural) | `IMPLEMENTED` |
| Kernel fuzzing (persistent fuzz target) | `IMPLEMENTED` |
| Kernel property testing              | `IMPLEMENTED` |
| Kernel rejection tests               | `IMPLEMENTED` |
| Mechanized core calculus             | `IMPLEMENTED` |
| Meta-theory / soundness proofs       | `IMPLEMENTED` |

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

| Replay component | Implementation | Regression evidence |
| --- | --- | --- |
| M5 executable reference checker and differential runner | `IMPLEMENTED` | `formal_coq_samples`, `formal_coq_stress_0` through `formal_coq_stress_7` |
| M5 observation and accounting protocol | `IMPLEMENTED` | `formal_capture_ledgers`, `formal_coq_capture_smoke`, `formal_coq_closure_protocol` |
| M6 typed evidence and indexed collection snapshots | `IMPLEMENTED` | `formal_coq_evidence`, `formal_coq_refinement` |
| M6 anchored multi-unit replay and tamper rejection | `IMPLEMENTED` | `formal_coq_build_replay`, `formal_replay_build_snapshot` |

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

Rocq proves refinement, termination, soundness and consistency for the
interpreter running the captured kernel. All 24 obligations in
`tools/formal/audit/obligations.tsv` have proofs against their registered
statements. The proof of `check_holds` supplies the simulation of `check`
used by the four final theorems. M7 remains `PARTIAL` because interpreting
the source still relies on the correspondence boundaries below. M5 and
M6 have separate release checks. See
[KERNEL.md](KERNEL.md#source-bound-native-kernel-verification) and
[TRUST.md](TRUST.md#55-native-kernel-correspondence-m7).

| Link | State (`STATUS.md` legend or `obligations.tsv`) |
| --- | --- |
| Whole-file capture into `NativeKernelText.v`, 32 pinned identities | `IMPLEMENTED`, checked by `verify_native_source.sh` |
| Parse and overload resolution of the captured text, entry point `check` | `PROVEN` (`source-is-parsed`, `entry-point`) |
| Formal C++ execution (`NativeCxx*.v`) | `IMPLEMENTED`; adequacy for ISO C++ tested, trusted |
| Clang 22 x86-64 execution in `Builder::subtract` | `PARTIAL`. `byte_call_source` covers empty tables and signed 128-bit subtraction across checked System V AMD64 placements. Replay follows `clone`, normal return or the branch to the overflow handler. For an empty left table, `guarded_subtraction` continues through a linked right tree with checked service responses. The nonempty clone, actual callee effects and unwinding remain open. `check_series_exact` characterizes observable byte sequences for usable repeated entries. On success the interpreted method returns the same value without an exception. `coefficient_bytes` covers the inlined coefficient subtraction under its register and field conditions. The [object check](CI.md#native-kernel-refinement-checks-m7) matched 293 bytes and one relocation in the fresh and development builds. Nonempty trees, error construction and the path from the public entry remain open. |
| Refinement implies native soundness | `PROVEN` (`refinement-suffices`) |
| Model soundness and consistency | `PROVEN` |
| `refinement`, `termination` | `PROVEN` for every admitted call in the interpreter (`source_refinement`, `source_termination`) |
| `native-sound`, `native-consistent` | `PROVEN` in the same semantics (`source_soundness`, `source_consistency`) |
| Storage on return and unwinding | `PROVEN` for the four caller arguments (`source_preserves_storage`) |
| Interleaved buffers | `PROVEN` for the operations and disjoint storage described by `shared_history` |
| Shared container heaps | `PROVEN` in `container_replay` for sequences of buffer edits and borrowed-key erasures on two represented tables with a steady strict weak comparator. `fault_at` identifies the same first failing edit and matching earlier replies. |
| Linear fact storage | `PROVEN` in `published_facts` and `published_exits` for reservation, range-based copies from proof subobjects, live spans, translation, refutation and cleanup on fresh heaps for a linear step at the root or below matching universal introductions. |
| Linear root decision | `PROVEN` in `linear_root_sound` for the fresh heap projection starting from a callable input with linear root evidence. It validates the goal and checks each fact before copying it. A true decision implies model acceptance and semantic truth. Nine concrete comparisons with `check` cover decisions and final storage. |
| Linear evidence in caller storage | `PROVEN` in `linear_public_sound` for a callable input with linear root evidence, including aliases permitted by `callable`. It validates the goal, checks facts before copying and preserves the caller heap on return and unwind. For a publication, `published_linear_policies` aligns the argument bindings and guard state with the captured execution under allocator replay. Equality of both decisions for every input remains open. |
| Scope changes before checking evidence | `PROVEN` for the two pops in `pop_then_check` and the matching introduction in `enter_universal`, under their representation and input conditions |
| Matching universal prefixes | `PROVEN` in `published_stacks` for the two buffer passes constructed from a published goal and its evidence |
| Binder storage | `PROVEN` in `published_capacity` for the bound from the actual validator and in `published_buffers` for the full sequence of binder edits replayed through the evidence prefix |
| Allocation counters | `PROVEN` in `published_intervals` for the validation traversal and the matching evidence pushes on the guard heaps, with disjoint intervals and unchanged requests outside them |
| Public call and allocation | `PROVEN` in `published_execution` for the original parameter bindings, guards and construction, in `published_policy` for a common prefix schedule and in `replay_public` for rescheduling a returning call with fixed operand trials |
| Builder lookup | `PROVEN` in `compared_builder` for the three typed maps and represented trees when both searches return normally |
| Argument expressions in the two calls guarding publication | `PROVEN` for all permutations in `entry_argument_order` |
| Parameter initialization at the two guards | `PROVEN` in `validation_bindings` and `evidence_bindings` for every defined outcome after argument evaluation, and in `published_parameters` on both original guard stores |
| Arithmetic table construction | `PROVEN` in `float_order_sound` and `int_order_sound` for selected argument orders within the three builders, including the exact optional result on return, truth of each supplied row and storage-only exceptions |
| Arithmetic evidence at the public entry | `PROVEN` in `table_publication` for `NEFloat` and `NEInt` with selected orders in the outer checker frame, the dispatcher and the three builders. Type lists outside the decoding domain cannot supply a row. This theorem keeps the interpreter order inside the helpers. |
| Recursive argument evaluation | `PROVEN` in `recursive_publication` for the checker postcondition with any selected permutation at the 23 recursive calls, for all 19 evidence forms |
| Recursive arithmetic evidence | `PROVEN` in `nested_publication` from the public entry through the 23 recursive sites and all 19 evidence forms with a second order selection for the dispatcher, all three builders, twenty helpers and the three forwarding functions |
| Substitution in recursive evidence | `PROVEN` in `routed_publication` for the three premise constructors and all four traversal overloads with a third selection. `traversal_inventory` covers 43 direct calls, eight from the checker, four from the premise constructors and 31 from the traversals. |
| Argument evaluation with parameter initialization | `PROVEN` in `published_initializers` on both guard stores and in `combined_publication` with independent orders at the two public guards and all three recursive selections |
| Conditional elimination and induction | `PROVEN` in `branch_publication` with the selections from `combined_publication` and an additional selection at both rules. It covers both implications, extraction of the motive, recursive guard removal and predicate construction in both induction ranges. |
| Recursive type queries | `PROVEN` in `query_publication` at the three direct calls in `check_under` and during initial validation of the goal. The five indexed calls in `type_of_impl` use the term in the caller’s store to bound recursion. `live_publication` allows a separate order for nested validation across all nine evidence branches that invoke it. `system_publication` includes both admission queries for each fact and the goal and the conversion query in recursive value translation from `fact` and `refuted`. `ConditionOrder` reaches `truth` with separate orders for facts and the goal, including the repeated reads in the product test. |
| Caller storage and repeated calls | `PROVEN` in the interpreter. `inputs_exact` characterizes the four arguments by scalar bytes, storage blocks, generation checks and subobject reads. `checked_view` locates each argument in a single checked caller image. `public_placements` proves that planned allocations avoid all four views. `image_execution` derives the entry bound from caller operations and preserves input storage on return or unwind. `image_acceptance` gives replay and truth in every compatible context for a captured publication. `observed_exits` and `trace_publication` cover finite call histories. `run_checked_series` starts with a checked stack, possibly nonempty, and constructs the events of any finite sequence of call plans on the same image. `checked_mixed_batch` also allows changes of request and plan between positions, checks each image against the initial stack and recovers each publication by index. The correspondence of these observations to every host execution remains open. |

| Area | Results and remaining work |
| --- | --- |
| Checker and publication | The proof follows the captured `check_under` cases, including conditional elimination, linear arithmetic and induction. A published Acceptance contains the proposition checked in the caller's context. Invalidated handles and mismatched context revisions are refused. |
| Arithmetic | Integer and floating normalization, polynomial reading, multiplication and rendering, the linear Builder and certificate checks feed the checker proof. The two fact tables cover 10 integer and 59 floating rules. |
| Storage and unwinding | Copying, moves, lifetimes and storage requests use the platform's limits. Allocator refusal, excessive length and excessive array size have separate outcomes. Witnesses reach acceptance, rejection, exhaustion and a length failure. |
| Frame buffers | The captured methods and the checker agree on individual operations, including the result, updated elements, capacity bound and failures of reserve and push. A push that grows the array before copying an element uses ordered allocation counters within that call, including on failure. Successive reservations on one buffer share one allocator schedule through success or the first exception. Copying an indexed element into the same buffer and then popping it restores the contents and keeps the resulting capacity. One allocator schedule covers reservations, nonempty pops, clears and indexed copies across disjoint buffers, including failure of an element copy after array growth. The binder and premise stacks can feed `check_under` after both scopes close. A removed hypothesis cannot prove falsity in the empty context. For a matching sequence of universal introductions, validation starts with empty buffers, pops the binders and retains capacity through `clear`. Checking reuses this space without growing the array and restores the caller's context on normal return. One schedule covers both sequences of pushes and the intervening validation in the prefix replay. For the entire formula, a separate replay follows all binder paths, including existentials and siblings. It stops at the first exception or passes the retained array to the matching evidence prefix. The validator fixes the generation at `clear`. Both projections use one schedule with gaps for parameter cells and other work. Separate reruns of the public entry and its guards on that schedule agree with their original normal outcomes or report storage failure. The first failing operation in the complete run, other evidence paths, spans across mutations and other external arguments remain open. |
| Ordered tables | The heap proofs cover successor traversal, key cleanup on a throwing mapped constructor, insertion, removal and copy. Disjoint node storage gives the row bound and excludes sharing between owning tables. Rocq relates lookup, iterator endpoints, comparison, dereference and repeated erasure to checker operations on a represented map. Erasing keys borrowed from a second table preserves its nodes and references. For a key borrowed from a second table, `subscript_borrowed` preserves that table. On normal returns, both references name the same mapped value. A successful insertion invalidates stale checker references. A failed row request preserves the checker map. `borrowed_replay` derives the checker row grant from a successful node request. `subscript_write` relates writes of a supplied value and `paired_write` preserves joint placement. `subscript_placement` extends it given a disjoint block large enough for the new node. `paired_subtract` executes `subtract_wide` on both mapped references and `erase_zero` removes a zero row by borrowed key. `copy_then_subtract` runs the copy constructor and checks proposed blocks for the new cells. `grant_iff` characterizes the two-table allocator. `subtract_composed` derives the operands, replays the loop and proves the difference for every valuation. Allocation failure and coefficient or constant overflow discard the local table. `copy_then_report` includes the resolved overflow calls and return conversion. The earlier row decisions survive replay of the diagnostic request. If the string allocation fails, the local table is destroyed during unwinding. `copy_automatic` derives the fresh node placements after copying or proves that the supplied reservations leave no layout. `charged_steps` checks the current live blocks on each grant. `last_refusal` distinguishes a platform refusal from a lack of room. `subtract_image` derives the donor placement and all remaining reservations from a supplied image of expression owners with checked node capacities and alignment. `check_nested` separates interior maps by their paths and generations. `nested_replay_at` recovers the surrounding reservations and the actual entry clock of a successful retry. Establishing completeness of the image and relating the allocator history to the host remain open. The three typed Builder maps and their trees use the captured comparator and agree on the row if both lookups return. Each search unwinds on a storage failure. `builder_storage_search` identifies a hit in the supplied image after accounting for allocations of earlier keys and values. It requires a matching rooted tree and sufficient space for node members. For direct map fields, insertion and erasure preserve a checked owner image under the stated heap and allocation conditions. Old row references expire on a structural write. Relating allocation histories and preserving the tree representation at all checker call sites remain open. |
| Evaluation order | `inventory` and `guard_counts` cover 950 direct call sites with at least two explicit arguments in resolved function bodies outside the heap interpreter. At 749 sites, `permuted_return` reproduces a normal interpreter return in every argument order when all live cells lie below the counter. This includes 227 sites with full outcome equality, 333 with at most one effectful argument and a failure classification, 36 involving moves, 96 using arithmetic `var` helpers, 19 reading through places with `*` or `->` and 38 additional sites using literal arithmetic or the captured falsity factory. All 19 calls to `validate_proposition` and 21 of the 24 to `check_under` are covered. `recursive_publication` proves the checker postcondition at every recursive call, including the three that build the induction base, induction step or existential premise and can throw. The general normal-return result remains open at these three and 198 other sites. `remaining_by_source` and `declaration_scope` locate these 201 sites in 46 callers across 12 files. `builder_groups` places 84 in `float_row_at`, 3 in `float_row_from` and 15 in `int_row`. `arities_and_counts` and `table_caller_covered` account for 136 of the 201 sites in 24 callers in the two arithmetic files. The dispatcher adds one site and twenty helpers add 33 to the 102 in the builders. `substitution_sites` and `premise_groups` account for 20 more in the substitution overloads and three in the premise constructors. Of the remaining 42, three are recursive. `branch_inventory` counts nine of the other 39 in the checker, the recursive natural guard and the predicate. `branch_publication` includes those nine. `sites_with_typing` counts 14 of the 39 when the five indexed calls in recursive typing are included. `scheduled_exit` preserves the replay in every compatible context. `mixed_publications` proves equality of the entire Acceptance when both runs publish. `live_publication` derives recursion bounds from the live evidence and propositions and selects the type-query order in all nine evidence cases with nested validation. `completed_live_check` excludes `Undefined` and `Terminated` at completion. `system_publication` carries selected linear queries through recursive evidence and public binding. `translation_inventory` counts four more sites in `bound` and `define_conversion`. `condition_inventory` adds two in `unbounded` and `outside`, bringing the composition to 20 of 39. `normal_publication` adds normalization during reflexivity. The floating and integer schedules cover 17 more direct sites by caller, bringing the covered paths to 37 of 39. `joint_execution` adds `round_cell` and `compare_lists` through normalization in reflexivity. This accounts for all 39 standalone sites by caller on these paths. Other routes to normalization remain open. These safety proofs permit storage failures when the order changes, so the general normal-return count stays at 749. The counts exclude member dispatch, default arguments and constructor initializer lists. Under additional caller binding premises, `conditional_return` covers 769 of 950 sites. `extended_result` covers 802 of 950, adding 14 sites with an unshadowed move cast and 19 with a readable floating format. It leaves 148 sites outside this conditional result. For 52 of these, `classified_routes` accounts for nested schedules including storage failures. Two successful runs agree on the result and preserve the caller heap. Another 16 integer sites have the same outcome classification. `mono_results` adds 14 sites with braced premise lists. `recursive_result` brings conditional return agreement to 805 sites, including all 24 calls to `check_under`. At three recursive premise sites, `premise_site_exits` also covers exceptions and other exits. `binder_result` adds eight quantified substitution sites, bringing conditional return agreement to 813 sites. `quantified_defined` excludes undefined and terminated exits at these eight under stronger typing premises. `paired_site_result` covers the eight other substitution sites. Another four sites in `check_under` cover construction of the select term, the two branch goals and the induction motive. Twelve cast sites, four bit tests and two magnitude divisions extend conditional return agreement to 831 sites. Seven more occurrences cover vector and bound arguments, rounding, both conversion limits and the upper constraint. This brings conditional return agreement to 838 sites. Three predicate comparisons and the scaling call bring conditional return agreement to 841 sites. The two integer quantifier calls bring this to 843. The existential premise and conversion call bring this to 845. `classified_partition` accounts for the complete direct-call inventory. It gives 848 conditional return proofs including `induction_step`, `f1` and `f2`, and a separate group of 102 checked sites including 89 nested row calls. Eight more sites from the first group also have checked exit proofs. Under the site and environment premises, `finite_selection` extends successful source replay to every completed outer argument selection, allowing a service-backed storage failure and a different fresh counter. `orders_deliver` covers the 110 checked sites without a source success premise. `nested_finite` allows independent order choices down direct argument chains. Of 219 direct parent and child pairs, 63 child occurrences in 52 parents pass the replay test. `plans_defined` covers 102 sites under typed or row premises, including eight already among the 813. Separately, consecutive direct reference bindings can be permuted recursively. Of 308 examined bodies, 47 have adjacent resolved reference parameters, including 19 mixed signatures. Another rule permits one checked non-span value amid references. Together the rules have 75 candidate signatures. Immediate binding during evaluation covers 23 direct sites under conditions on local names and field paths. This count can overlap the 769 sites. Composing groups covers 91 candidate signatures. The aggregate move check accounts for writes to the source. Including spans brings the inventory to 105 disjoint pairs in 92 candidate signatures. General interleavings, permutations of value conversions and the remaining exception orders are open. |
| External trust | The compiler, host ABI, standard library and adequacy of the source interpreter remain explicit in [the trust inventory](../tools/formal/audit/residual_trust.tsv). The release commit and its gate results remain to be recorded. |

The complete implementation scope is in `KERNEL.md` section 17.1. For closure,
require the actual-checkout evidence specified in
[CI.md](CI.md#native-kernel-refinement-checks-m7), together with the universal
native correspondence obligation in `TRUST.md` 5.5. Neither passing a finite
suite nor adding an entry to `Audit.v` is a completion certificate.

### Native kernel verification results

The full native audit on `5db2cc4d` covered 7,686 theorems, 24 of 24 registered obligations and 771 specification definitions.
Focused Rocq checks through `5e4f6e8b` closed 209 additional M7 queries
for linear evaluation, expression storage, source tables and subtraction.
For whole expressions, `checked_replay` reconstructs the trees from
the supplied heap. For two whole borrowed expressions, `stack_replay`
includes the allocations of all supplied caller cells. The shared
statement registry at `69dfab25` contains 7,944 entries including 49
separate additions. Another 139 M7 queries closed across 19 modules
for Boolean translation and caller storage. The registry at `6d516809`
contains 8,083 entries. A further 47 results for scheduled execution,
floating operations and normalization brought the registry to 8,130
at `136c65f3`. Another 60 queries covered replay refusal,
normalization depth, reflexivity dispatch and arithmetic evaluation.
The registry reached 8,190 entries at `c64ad8fc`. Another 158 queries
closed for comparator recursion, mixed requests, nested references,
allocation separation and lookup in the three Builder maps. The registry
reached 8,348 entries at `aa6df9f7`. The next 164 queries cover direct
map edits, placement and iterator lifetimes, including execution and
byte-image examples. At `6d7231ed` the registry contained 8,512 entries.
Another 117 results cover copy placement, allocator requests, declaration
and release. The registry reached 8,629 entries at `ca2de93e`.
Another 197 results cover public scheduling, batches, placement and
allocator responses. The registry reached 8,826 entries at `e4c68b34`.
Another 131 results cover indexed arguments, recursive reference binding
and uniform checked batches. The registry reached 8,957 at `700285a3`.
Another 137 results cover value placement, interleaved evaluation and
nested fields. The registry reached 9,094 entries at `a6fc9acd`.
Another 46 results cover parameter groups and unwind behavior. The
registry reached 9,140 entries at `889e6d09`.
Another 78 results cover moves, spans and scheduling across recursive
calls. The registry reached 9,218 entries at `339d1fd1`.
Another 39 results separate entry refusal from execution of the body at
23 direct call sites. The registry reached 9,257 entries at `8ce67d65`.
The next 156 results cover immediate values, binary returns and exact
arithmetic guards for the modeled two-parameter `int` function. Another
47 cover `checked_index_add`, its five direct calls and recursive
substitution plans. The checked value or substitution exception agrees
with the source interpreter when neither side has a storage failure.
The registry reached 9,460 entries at `cf6a99d0`.
Another 111 results cover allocation lifetimes, temporary node placement,
recorded public calls and the five parsed calls to `checked_index_add`.
The registry reached 9,571 entries at `1bd0f6c7`. Another 98 results
cover completed executions at the five index sites and extend the
normal-return partition. The registry reached 9,669 at `196ec82e`.
Another 120 results cover nested row evaluation and live bindings,
bringing the registry to 9,789 entries at `fd51066e`. Another 57
results cover integer schedules, widths and local lifetimes, reaching
9,846 entries at `bb9d8a1e`. Another 89 results cover monotonicity
sites and recursive premise calls. The registry reached 9,935 entries
at `d5be0623`. Another 100 results cover binder increments, quantified
substitution and independent nested orders. The registry now contains
10,035 names at `aa35c51b`. Another 68 results cover independent
orders in both recursive arguments of connective and equality
constructors. The registry reached 10,103 names at `2757dd4c`.
A further 68 results cover the remaining four sites in `check_under`
and common postconditions, bringing the registry to 10,171 names.
Another 74 results cover the cast and bit test arguments, magnitude
division writes and frame release. The registry reached 10,245 names.
A further 119 results include exact rounding on fine cells and the
attainable interval of conversion counts. The registry reached
10,364 names. Another 110 results cover the three predicate calls,
negation paths and the scaling branch. The registry reached 10,474 names.
A further 119 results cover floating rows 2 through 9, shared exit
conditions for 106 calls and nested integer quantifier orders. The
registry reached 10,593 names.
A further 117 results cover the existential premise, conversion
from a live type span and the meaning of returned expressions for
12 fact rows. The registry reached 10,710 names.
A further 142 results include two more fact expressions, replay
with multiple moved objects and a conditional classification of
all 950 direct call sites. The registry reached 10,852 names.
The next 150 results connect the groups by a common replay theorem,
cover finite depth limits and justify callback and parameter bindings.
The registry reached 11,002 names.
Another 150 results cover independent choices at nested direct calls,
preservation of trial checks and exceptional exits. The registry
reached 11,152 names.
A further 176 results track the same node lifetimes from copy placement
through subtraction and cleanup. They cover terminal refusals, checker
request counts, result ownership and stale releases. The registry
reached 11,328 names.
Another 200 results connect borrowed cells to allocation tickets,
predict constructor refusals at the modeled request clocks, and
bound the live blocks in a series of replays. The retry proofs
distinguish a finite service outage from insufficient placement space.
The registry reached 11,528 names.
The next 212 results identify the first overflowing coefficient and
both exact Builder diagnostics. The executable replay check covers
mixed returns and exceptions, relates each constructor prefix to its
unchanged modeled service, and locates the first unplaceable request.
The registry reached 11,740 names.
The next 212 results cover outer argument choices based on the
intermediate state and earlier results. Under the recorded call
premises they identify a plan attaining the common depth bound
and distinguish exceptions in arguments from those in the body.
The registry reached 11,952 names.
The next 235 results extend these policies across tested nested
orders. They give a common depth threshold, distinguish conditional
substitution failures from returns, and verify a finite check for
all outer orders starting at one state.
The registry reached 12,187 names.
A further 243 results cover interleaved reference checks at 23 field
sites. After successful entry, all 390 site and schedule pairs can
be replayed under the model's path and environment conditions.
The registry reached 12,430 names.
The next 262 results cover an exact peak and a minimum pool of
node addresses across mixed subtraction replays. The allocation log
preserves the lifetime numbers and caller tables at each cut.
The registry reached 12,692 names.
Another 308 results identify each release by the position of its grant,
characterize live owners and residual allocations, and preserve those
origins across packed replays. The registry reached 13,000 names.
The next 312 results check caller histories, reference expiry and the
owner slots of all four input roles. They cover every order obtained by
swapping adjacent independent writes. The registry reached 13,312 names.
Another 323 results reconstruct shortest caller histories and check
series of observed source calls. The checker distinguishes insufficient
depth from a contradiction and recovers semantic truth for published
goals in matching runs. Together with 22 separate typed Law replay
results, the registry reached 13,657 names.
Another 358 M7 results cover variable System V AMD64 placements,
direct subtraction from caller bytes, and replay across calls.
The registry reached 14,037 names including 22 more typed Law
replay results.
Another 343 M7 audit entries cover traversal of a nonempty right table,
the order of visited rows, service boundaries and overflow.
The registry reached 14,396 names with 16 further typed Law results.
Another 192 M7 theorems cover Clang container layouts, stack access,
allocation limits, exceptional returns and construction of right-table
inputs with both checker stacks live. The registry reached 14,596
names, including 8 further typed Law results.
The next focused checks connect the recorded entry state to
validation, reuse of both buffer arrays, evidence replay and
publication. The entry safety proof for the modeled orders is
independent of the recorded verdict.
A further 87 results connect both validation passes to container
placement checks. For an empty left table and checked service returns,
the instruction replay and source model agree on the first overflowing
row or the final arithmetic decision. Both buffer headers survive
the constant path. The destination tree and actual library calls
still need machine proofs.
A further 50 results extend the frame check to every reserved byte
of both backing arrays and earlier allocations, including partial
boundary words. The proof covers all modeled subtraction stops for
the empty-left case with checked service replies.
The host must still supply a complete log, faithful pointer origins
and the correspondence with recorded inputs.
A new full audit is pending.
The host comparison covered 2,157,408 states. The Rocq comparison covered 79,976 states and 192 rule verdicts.

The [measured revisions and test conditions](evidence/1.2.0.md#native-kernel-checks)
limit these results to development builds.

# C++ integration status

The [Linux x86-64 release check](CI.md#c-integration-release-check) exercises
these profiles with Clang 22. Each `IMPLEMENTED` rating applies to the
scope in its row. [Release approval](#120-release-criteria) remains open.

| Capability | Status | Tested scope | Sample checks |
| --- | --- | --- | --- |
| Clang-based C++ semantic integration | `IMPLEMENTED` | Driver and libclang release, target and configuration checks | `negative_analysis_target` |
| Clang AST bridge | `IMPLEMENTED` | [Resolved declarations, conversions and layouts](evidence/cpp.md#semantic-bridge) | `unit_abi_snapshot_test` |
| Source mapping | `IMPLEMENTED` | Presumed paths, locations and debug info | `e2e_erasure_source_mapping` |
| C++ name lookup reuse | `IMPLEMENTED` | Argument-dependent lookup and contextual names | `conformance_ordinary_cpp` |
| C++ overload-resolution reuse | `IMPLEMENTED` | Constrained overloads and operator calls | `e2e_operator_calls` |
| C++ template interoperability | `IMPLEMENTED` | [Per-specialization contracts](evidence/cpp.md#templates-and-constraints) | `e2e_verified_templates` |
| C++ `constexpr` interoperability | `IMPLEMENTED` | Clang constant evaluation in the selected standard | `conformance_ordinary_cpp` |
| C++ exceptions model | `IMPLEMENTED` | [Normal and exceptional paths](evidence/contracts.md#exceptions), handlers and cleanup | `e2e_exception_handlers` |
| C++ RTTI model | `IMPLEMENTED` | [Known complete objects](evidence/cpp.md#runtime-type-information), cast chains, class identity and null tests | `e2e_rtti`, `e2e_verified_observations` |
| Local closure aliases and named calls | `IMPLEMENTED` | Shared mutable captures, direct copies and generic specializations | `e2e_verified_observations`, `negative_lambdas` |
| Named module verification interfaces | `IMPLEMENTED` | [Exported contracts, Law replay and trust dependencies](evidence/cpp.md#c-language-modes) with a matching consumer declaration | `e2e_named_modules`, `e2e_safety_subset`, `e2e_law_exchange` |
| C++ ABI preservation | `IMPLEMENTED` | Native calls, signatures and layouts after erasure | `e2e_abi_equivalence` |
| libc++ interoperability | `IMPLEMENTED` | Matching library on both sides of the link | `e2e_native_interop` |
| Existing native library interoperability | `IMPLEMENTED` | Separately built C and C++ archive | `e2e_native_interop` |
| C interoperability | `IMPLEMENTED` | C linkage, dialect selection and native clients of erased headers | `e2e_c_interop`, `negative_c_interop`, `e2e_erased_headers` |
| Objective-C++ interoperability | `IMPLEMENTED` | [Checked C++ regions](evidence/cpp.md#interoperability) and native Objective-C with GNU libobjc | `e2e_objective_cpp_programs`, `e2e_objective_cpp_libraries` |
| JNI interoperability | `IMPLEMENTED` | Generated JNI headers and JVM calls under `-Xcheck:jni` | `e2e_jni` |
| N-API interoperability | `IMPLEMENTED` | Node-API v8 callbacks and invalid arguments | `e2e_napi` |
| WASM target compatibility | `IMPLEMENTED` | [Freestanding wasm32 execution and wasm64 compilation](evidence/cpp.md#jni-node-api-and-webassembly) | `e2e_wasm`, `e2e_wasm_runtime` |

[Lambda coverage](evidence/cpp.md#lambda-expressions) remains `PARTIAL`.
General RTTI verification under COVERAGE-029 remains open. [Foreign calls
and callers](#ffi-status) have separate trust boundaries.

# C++ standard compatibility

| C++ mode | Status | Representative coverage | Sample checks |
| --- | --- | --- | --- |
| C++98/03 | `IMPLEMENTED` | Both spellings, nested templates and names that become keywords in C++11 | `conformance_standard_modes`, `unit_words_test`, `unit_projection_test` |
| C++11 | `IMPLEMENTED` | Variadic templates, lambdas, `noexcept` and `static_assert` | `conformance_standard_modes`, `unit_words_test` |
| C++14 | `IMPLEMENTED` | Generic lambdas, init-capture and loops in `constexpr` functions | `conformance_standard_modes` |
| C++17 | `IMPLEMENTED` | Folds, aligned aggregates and `noexcept` callbacks | `conformance_standard_modes`, `conformance_ordinary_cpp` |
| C++20 | `IMPLEMENTED` | Concepts, constrained overloads, `consteval` and native module imports | `conformance_standard_modes`, `conformance_ordinary_cpp`, `conformance_words_as_cpp` |
| C++23 | `IMPLEMENTED` | Both branches of `if consteval` and native module imports | `conformance_standard_modes`, `conformance_ordinary_cpp`, `conformance_words_as_cpp` |
| C++26 | `IMPLEMENTED` | Clang 22 (`c++26` / `c++2c`), native pack indexing, module imports and distinct library model bindings | `conformance_standard_modes`, `conformance_ordinary_cpp`, `conformance_words_as_cpp`, `unit_resource_models_test` |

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

These rows cover the verified subset. Calls require established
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

| Collection index operation | Status | Regression |
| --- | --- | --- |
| Explicit integral conversions, promotions and shifts | `IMPLEMENTED` | `e2e_integer_domains`, `negative_integer_domains_adversarial` |
| Pure scalar expressions, including unguarded verified calls | `IMPLEMENTED` | `collection_bound_calls.cpp`, `negative_integer_domains_adversarial` |
| Selected guarded scalar calls, refined arguments and dependent results | `IMPLEMENTED` | `e2e_dependent_applications`, `negative_integer_domains_adversarial`, `unit_vir_archive_test` |
| Contract-characterized bounds at fixed clause arguments | `IMPLEMENTED` | `e2e_dependent_applications`, `unit_quantified_propositions_test`, `negative_characterized_applications` |
| Guard checks before folding constant indices and alias defaults | `IMPLEMENTED` | `negative_integer_domains_adversarial`, `e2e_refinement_index_resolution` |
| Quantifier positions in postconditions, function invariants and entry snapshots | `IMPLEMENTED` | `e2e_integer_domains`, `negative_quantified_propositions` |
| Predecessor and zero-arm positions in induction | `IMPLEMENTED` | `e2e_integer_domains`, `negative_quantified_propositions` |

[Collection observations](evidence/proofs.md#collection-observations)
cover mathematical values. [Standard library models](#standard-library-verification-status)
cover the runtime containers.

# Termination status

| Capability                   | Status        |
| ---------------------------- | ------------- |
| Recursive calls with measures | `IMPLEMENTED` |
| Explicit `decreases` clauses | `IMPLEMENTED` |
| Well-founded recursion       | `IMPLEMENTED` |
| Termination checker          | `IMPLEMENTED` |
| Mutual recursion policy      | `IMPLEMENTED` |
| Termination diagnostics      | `IMPLEMENTED` |
| Nontermination isolation     | `IMPLEMENTED` |

Recursive calls and continuing loop paths must decrease their declared
unsigned or natural measures, lexicographically for lists. Totality also
requires termination of dependencies. See [measures and partial correctness](evidence/control-flow.md#termination-and-totality).

# C++ safety status

These rows cover modeled operations in verified bodies, the scope of
[the G10 safety gate](evidence/v1.md#v1-closure-c-safety-semantics-g10).
[Safety obligations and regression tests](evidence/storage.md#safety-obligations)
describe what each check establishes.

| Capability                            | Status        | Checked in the verified subset |
| ------------------------------------- | ------------- | ------------------------------ |
| Signed-overflow reasoning             | `IMPLEMENTED` | Representability after promotion, including signed minimum divided by −1 |
| Division-by-zero reasoning            | `IMPLEMENTED` | Nonzero divisors for both division and remainder |
| Shift validity                        | `IMPLEMENTED` | Count, promoted operands and language-mode rules |
| Bounds checking                       | `IMPLEMENTED` | Array, capability region and container extents |
| Nullability reasoning                 | `IMPLEMENTED` | Null observations, guarded grants and literal null arguments |
| Object lifetime model                 | `IMPLEMENTED` | Tracked locals, temporaries, live owners and container storage generations |
| Reference validity                    | `IMPLEMENTED` | Binding, selected elements, supported return sources and invalidation |
| Pointer arithmetic                    | `IMPLEMENTED` | Built-in subscripts and dereferenced sums in either operand order |
| Pointer provenance                    | `IMPLEMENTED` | Original array or pointer root, version, extent and access grant |
| Aliasing                              | `IMPLEMENTED` | Shared versions and invalidation of possibly overlapping storage |
| Move semantics                        | `IMPLEMENTED` | Memberwise moves, owner transfer and sequence invalidation |
| Destruction                           | `IMPLEMENTED` | Preconditions and order at modeled scope exits and during unwinding |
| Uninitialized reads                   | `IMPLEMENTED` | Definite assignment along every evaluated path |
| Cast validity                         | `IMPLEMENTED` | Selected conversions, same-type reference identity and checked class casts |
| Data race reasoning                   | `IMPLEMENTED` | Confinement of thread-local state and exclusion of unmodeled interference |
| Implementation of C++ safety analysis | `IMPLEMENTED` | Definedness obligations and rejection of unsupported operations |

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

| Capability                                   | Status        |
| -------------------------------------------- | ------------- |
| Explicit V1 verified subset (RFC 0022)       | `IMPLEMENTED` |
| Annex X constructs verified in a body        | `IMPLEMENTED` |

The [Annex X manifest](../tests/fixtures/subset/manifest.tsv) classifies
151 constructs. The [subset tests](evidence/storage.md#annex-x-and-refused-programs)
exercise a verified form and a refused twin for each of the 151 constructs.
The scope follows RFC 0022. It includes confined scalar lifetimes,
coroutines with immediate resumption and named modules with explicit
verification interfaces. Other uses still require a matching semantic model.

# Unsafe and trusted boundary status

| Capability                          | Status        |
| ----------------------------------- | ------------- |
| `unsafe` syntax                     | `IMPLEMENTED` |
| `trusted law`                       | `IMPLEMENTED` |
| Trusted memory propositions         | `IMPLEMENTED` |
| Unsafe-to-verified transition rules | `IMPLEMENTED` |
| Unsafe dependency reporting         | `IMPLEMENTED` |
| Trust propagation                   | `IMPLEMENTED` |
| Assumption closure                  | `IMPLEMENTED` |
| Trust reporting (closures, categories) | `IMPLEMENTED` |
| Trust report output (text and JSON) | `IMPLEMENTED` |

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

| Boundary | Status | Tested scope | Sample checks |
| --- | --- | --- | --- |
| C | `IMPLEMENTED` | [C90 through C23](evidence/cpp.md#interoperability), static and shared ELF libraries, structs, buffers and callbacks | `e2e_c_interop`, `negative_c_interop`, `e2e_native_interop`, `e2e_erased_headers` |
| Objective-C++ | `IMPLEMENTED` | Checked C++ regions, native programs and ELF libraries with GNU libobjc | `e2e_objective_cpp_programs`, `e2e_objective_cpp_libraries`, `negative_objective_c_in_checked_code` |
| Objective-C++ file selection | `IMPLEMENTED` | Clang suffixes, language flags and interface modes | `unit_driver_languages_test`, `negative_objective_cpp_interfaces` |
| Objective-C++ region erasure | `IMPLEMENTED` | Native messages, ARC and C linkage | `e2e_objective_cpp`, `e2e_objective_cpp_arc`, `e2e_objective_cpp_c_linkage` |
| JNI | `IMPLEMENTED` | Generated headers and JVM calls under `-Xcheck:jni` | `e2e_jni` |
| N-API | `IMPLEMENTED` | Node-API v8 callbacks and invalid arguments | `e2e_napi` |
| WASM imports/exports | `IMPLEMENTED` | Freestanding wasm32 module and host calls | `e2e_wasm`, `e2e_wasm_runtime` |
| Inline assembly | `IMPLEMENTED` | GNU operands, clobbers and rejection of unmodeled jumps | `e2e_ffi_platform`, `negative_cross_tu` |
| OS APIs | `IMPLEMENTED` | POSIX reads, error paths and output buffer effects | `e2e_ffi_platform` |
| Verified FFI contract format | `IMPLEMENTED` | Versioned C17 and C++20 scalar prototypes and contracts | `e2e_ffi_contracts` |
| FFI contract checker | `IMPLEMENTED` | Signature matching, proof replay, object and shared library reproduction | `e2e_ffi_contracts` |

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

| Tool                                 | Status        |
| ------------------------------------ | ------------- |
| Clang-compatible driver              | `PROTOTYPE`   |
| `cppl build`                         | `PROTOTYPE`   |
| `cppl check`                         | `PROTOTYPE`   |
| `cppl prove`                         | `PROTOTYPE`   |
| `cppl explain`                       | `PROTOTYPE`   |
| `cppl trust-report`                  | `IMPLEMENTED` |
| LSP: sync and diagnostics            | `IMPLEMENTED` |
| LSP/CLI: canonical clause formatting | `PROTOTYPE`   |
| LSP: case completion and hover       | `PROTOTYPE`   |
| LSP: C++ and C++L completion         | `PROTOTYPE`   |
| LSP: signature help                  | `PROTOTYPE`   |
| LSP: hover over C++ and C++L names   | `PROTOTYPE`   |
| LSP: verification status in editors  | `PROTOTYPE`   |
| LSP: code actions                    | `PROTOTYPE`   |
| LSP: semantic tokens (all names)     | `PROTOTYPE`   |
| LSP: definition and declaration      | `PROTOTYPE`   |
| LSP: references and highlights       | `PROTOTYPE`   |
| LSP: document outline                | `PROTOTYPE`   |
| LSP: folding and selection ranges    | `PROTOTYPE`   |
| LSP: build flags (compile_commands)  | `PROTOTYPE`   |
| LSP: imported verification interfaces | `PROTOTYPE`  |
| LSP: inlay hints                     | `PROTOTYPE`   |
| LSP: background compiles, cancel     | `PROTOTYPE`   |
| LSP: workspace index and symbols     | `PROTOTYPE`   |
| LSP: rename                          | `PROTOTYPE`   |
| IDE proof goals                      | `PROTOTYPE`   |
| Proof navigation                     | `PROTOTYPE`   |
| Counterexample UI                    | `PROTOTYPE`   |
| Structured diagnostics               | `IMPLEMENTED` |
| Installed package and archive        | `PARTIAL`     |

See [driver, editor and installation coverage](evidence/tooling.md)
for the supported operations and their limits.

# Standard library verification status

The status of each row applies to the tested subset in the last column.
Proofs using library summaries depend on the assumptions in `TRUST.md`.
The broader targets for complete implementations in COVERAGE-081 through
COVERAGE-096 remain open, as does independent verification of the library
implementations themselves.

| Area                       | Status        | Tested subset |
| -------------------------- | ------------- | ------------- |
| Primitive types            | `IMPLEMENTED` | Integer comparisons, representability, unsigned bit queries and floating predicates |
| `std::array`               | `IMPLEMENTED` | Fixed products, element places, bounds and whole-array reads |
| `std::span`                | `IMPLEMENTED` | Dynamic extent, capabilities and view invalidation |
| `std::optional`            | `IMPLEMENTED` | Engagement, payload access and updates, comparisons and `value_or` |
| `std::variant`             | `IMPLEMENTED` | Indexed alternatives, valueless state, payload access and updates, comparisons |
| `std::expected`            | `IMPLEMENTED` | Value and error states, guarded access, updates, comparisons and fallbacks |
| `std::vector`              | `IMPLEMENTED` | Length, element access, mutations and storage generations |
| `std::string`              | `IMPLEMENTED` | Length, character access, mutations and storage generations |
| Smart pointers             | `IMPLEMENTED` | Closed groups of local unique, shared and weak handles to scalars |
| Standard algorithms        | `IMPLEMENTED` | Numeric selection, midpoint and whole-array algorithms with default comparisons |
| libc++ specification layer | `IMPLEMENTED` | Release and ABI binding for public summaries and imported dependencies |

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

| Capability | Status | Scope |
| --- | --- | --- |
| Incremental verification architecture | `IMPLEMENTED` | Local Ninja builds schedule changed units and consumers of their interfaces. Every scheduled compile regenerates obligations and checks evidence. |
| Proof dependency graph | `IMPLEMENTED` | Source locations, unit-local VIR IDs, claim and interface dependencies, checked evidence and transitive definitions in trust reports. |
| Content-addressed proof cache | `IMPLEMENTED` | Canonical proof-search entries in a directory or in memory for one command. |
| Semantic invalidation | `IMPLEMENTED` | Search questions, their dependencies and verifier identity (TCB-CACHE-007). |
| Deterministic proof artifacts | `IMPLEMENTED` | Canonical evidence for the proof selected. |
| Cross-build proof reuse | `IMPLEMENTED` | Local directory shared across compatible builds, with each candidate rechecked. |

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

| Gate | What it covers | Status | Met |
| --- | --- | --- | --- |
| [G1](evidence/v1.md#v1-closure-syntax-g1) | C++L syntax | `IMPLEMENTED` | yes |
| [G2](evidence/v1.md#v1-closure-laws-and-kernel-checked-proofs-g2) | Laws and kernel-checked proofs | `IMPLEMENTED` | yes |
| [G3](evidence/v1.md#v1-closure-dependent-and-indexed-relationships-g3) | Dependent and indexed relationships | `IMPLEMENTED` | yes |
| [G4](evidence/v1.md#v1-closure-refinement-types-g4) | Refinement types, static and runtime-checked construction | `IMPLEMENTED` | yes |
| [G5](evidence/v1.md#v1-closure-equality-g5) | Equality | `IMPLEMENTED` | yes |
| [G6](evidence/v1.md#v1-closure-induction-g6) | Induction | `IMPLEMENTED` | yes |
| [G7](evidence/v1.md#v1-closure-termination-g7) | Termination | `IMPLEMENTED` | yes |
| [G8](evidence/v1.md#v1-closure-contracts-g8) | Contracts, within and across translation units | `IMPLEMENTED` | yes |
| [G9](evidence/v1.md#v1-closure-unsafe-and-trusted-boundaries-g9) | Explicit unsafe and trusted boundaries | `IMPLEMENTED` | yes |
| [G10](evidence/v1.md#v1-closure-c-safety-semantics-g10) | C++ safety semantics of the verified subset | `IMPLEMENTED` | yes |
| [G11](evidence/v1.md#v1-closure-proof-erasure-and-native-output-g11) | Proof erasure and native output | `IMPLEMENTED` | yes |
| [G12](evidence/v1.md#v1-closure-trust-reporting-g12) | Trust reporting | `IMPLEMENTED` | yes |
| [G13](evidence/v1.md#v1-closure-kernel-assurance-mechanized-model-g13) | Kernel assurance: mechanized model | `IMPLEMENTED` | yes |
| [G14](evidence/v1.md#v1-closure-adversarial-testing-g14) | Kernel and verifier assurance: adversarial testing | `IMPLEMENTED` | yes |
| [G15](evidence/v1.md#v1-closure-correspondence-tcb-g15) | Correspondence TCB | `IMPLEMENTED` | yes |
| [G16](evidence/v1.md#v1-closure-artifact-provenance-g16) | Artifact provenance | `IMPLEMENTED` | yes |
| [G17](#v1-closure-stability-g17) | Stability of the specification and the proof system | `IMPLEMENTED` | yes |
| [G18](evidence/v1.md#v1-closure-delivery) | Delivery: platforms, ABI and release | `IMPLEMENTED` | when `release.yml` attests the `v1.0.0` archive |

## V1 closure: stability (G17)

G17 applies to released versions. The [specification](SPEC.md) and
[grammar](GRAMMAR.md) for unreleased C++L 1.2.0 are drafts. Both can change
without a version bump. Kernel changes retain the semantic review and
versioning requirements of `KERNEL.md` 18.

The current calculus versions are `cppl-kernel-0.18.0` and
`cppl-core-0.18.0`. The compiler reads interface format 5 and checks
`cppl-verification-27` (TUBOUND-005, TUBOUND-013).
The [release checks](CI.md) require the specification and grammar
digests here when a version is frozen.

## V1 closure: delivery

The [tested platform and release profiles](evidence/v1.md#tested-platform)
cover Linux x86-64. The release candidate passed build, test and
installation. Publishing an archive also requires attestation by the
signed-tag workflow. The [ABI scope](evidence/v1.md#abi) is limited to
the selected Clang toolchain.
