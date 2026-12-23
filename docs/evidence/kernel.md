# Kernel rules and replay

[Implementation status](../STATUS.md#proof-system-status)

## Acceptance and proof rules

The native checker is the sole authority for core proof acceptance.
The kernel target links no other C++L component. Its toolchain and
C++ standard library remain dependencies of the logical checker.
The compiler rechecks accepted evidence before publishing it. The
standalone rechecker also checks evidence without linking the proof
producer (`architecture_dependency_boundaries`,
`architecture_recheck_boundary`, `unit_evidence_authority_test`).
The architecture row covers this separation of authority. The maturity
of individual kernel rules and the formal correspondence of the native
implementation are tracked separately.

The kernel implements nineteen rules:

```text
1. Reflexivity
2. Equality substitution
3. Universal introduction
4. Universal elimination
5. Implication introduction
6. Implication elimination
7. Hypothesis use
8. Conditional elimination
9. Linear arithmetic
10. Conjunction introduction
11. Conjunction elimination (left or right)
12. Disjunction introduction (left or right)
13. Disjunction elimination (a case for each side)
14. Falsity elimination (any goal, from evidence for False)
15. Induction (a universal over an unsigned machine integer type, from P(0) and
    the step below the type's maximum, or over `@Z` under the exact guard
    `0 <= n` of its binder, from P(0) and the step at nonnegative values; the
    kernel recovers the motive and states both premises)
16. Existential introduction (a witness of the binder's type, and evidence for
    the body at it)
17. Existential elimination (evidence for the existential, and for the goal
    from any value satisfying its body, stated by the kernel)
18. Floating-point facts (a row of the float lemma table)
19. Integer facts (a row of the integer lemma table)
```

The native checker represents the nineteen rules as typed proof
constructors. Rules 1, 2, 8 and 9 check normalization, substitution
under binders, both cases of a conditional and linear certificates over
the arithmetic translation in `KERNEL.md`. The translation accounts for
machine width and wrap. Coverage includes changed motives, malformed
evidence and certificate coefficients (`kernel_check_edges_test`,
`kernel_substitution_property_test`, `kernel_normalization_edges_test`,
`kernel_arithmetic_test`, `kernel_model_oracle_test`, `e2e_proof_evidence`).

In a disjunction, proof search can expose a conditional definition on
either side of an equality under conjunctions and disjunctions. It looks
through up to 32 leaves in the same scope per attempt. It transports the
whole goal by a checked definitional equality. An altered branch, binder
or definition can invalidate the evidence (`unit_arithmetic_test`,
`e2e_disjunction`, EQ-001, EQ-007, PROOF-002). Search remains bounded.

Rules 3–7 and 10–14 are implemented by the native checker. It checks
the binder type, the substituted body, the shifted hypothesis and each
premise, including both branches when eliminating a disjunction. The
bounded search can specialize a universal in stages when later arguments
depend on earlier ones. Either arm of a guard may suggest a value. The
proof must establish that guard before it can use the conclusion, even
when the conclusion is false. Coverage includes three successive
specializations, altered hypotheses, replay and erasure
(`kernel_check_test`, `kernel_adversarial_test`, `unit_arithmetic_test`,
`e2e_disjunction`, FORALL-001, PROOF-002). The mechanized correspondence
of the native implementation is tracked separately.

Guarded natural induction and keyed observations (RFC 0036) are exercised
by `kernel_induction_test`, `kernel_integer_domain_test` and the model
oracle. [RFC 0040](../rfcs/0040-derived-kernel-definitions.md) describes the
two derived operations. `apply_family` checks the declaration and actual
index types. `expand_membership` checks the value as well. In a scope
still under construction, `lowering::open_membership` retains typed
equalities for open arguments that would otherwise lose their type
checks. The obligation generator preserves separate domain conditions
and both membership checks for equality. The kernel checks the closed
goal. `kernel_definitions_test` checks capture under mixed binders,
mistyped unused arguments, conversions and malformed predicates.
`formal_coq_definitions` compares direct, staged and deferred application
for projected fields under outer binders. It checks the closed proofs with
both checkers, varying integer keys from 1 to 64 bits, the record identity
and whether the predicate uses a Boolean flag. It also compares normalization
at the depth limit after adding wrappers to a rank-128 expansion.

`define_recursive` checks the base and successor even at rank zero.
Its predecessor result is the only recursive reference. The kernel
admits the generated definitions in ascending rank order. Tests compare
every rank through 128 with independent iteration and check atomic
failure on a late ID collision. `unit_evidence_test` rechecks a family
indexed by a recursive result after serialization and rejects an altered
base and a cycle. Known-answer tests pin the serialized bytes for a
wrapping successor and a dependent projection from an indexed record.
The tests also check the successor's normal form and reject a change
of signedness in the projection proof. `kernel_definition_allocation_test`
injects allocation failures in each builder and checks for leaks, partial
publication and invalidation of prior evidence. The checker uses its
existing nineteen rules throughout.

The [Rocq model](../KERNEL.md#17-mechanization-plan) proves soundness for
all nineteen rules, including normalization and arithmetic. For any
successful ordered admission, `OrderedModel.v` constructs a model and
proves that neither the full checker nor bounded replay accepts evidence
for `False`. It also proves that an accepted equality of integer literals
requires identical values. Every result in a replayed document has
the prescribed meaning in the same model. No position can report
`PROVEN` for `False`. `DerivedDefinitions.v` proves formation,
substitution semantics, soundness of accepted instances, parameter
order, equivalence of staged and full application, and agreement of
the emitted list after admission with direct iteration of the base
and step bodies. All twenty entries in
`AuditOrderedModel.v` are closed under the global context. The C++ checker
remains in the logical TCB pending [native correspondence](../STATUS.md#native-kernel-refinement-m7).

## Executable foundation judgments

The [versioned calculus](../KERNEL.md) has four directly testable judgments.
Each uses the same context of ordered definitions and the same de Bruijn
indices as the checker.

| Judgment | Implementation | Regression tests |
| --- | --- | --- |
| Evidence checks against a proposition | `check` and `check_under` in `kernel/src/check.cpp` implement the nineteen rules above | `kernel_check_edges_test`, `kernel_adversarial_test`, `kernel_model_oracle_test` |
| A term has a type and a proposition is well formed | `type_of` in `context.cpp` and `validate_proposition` in `check.cpp` | `kernel_malformed_test`, `kernel_value_model_test`, `kernel_integer_domain_test` |
| A term reduces to a normal form | `normalize` unfolds admitted definitions and reduces integer and floating primitives within the core limits | `kernel_normalization_edges_test`, `kernel_float_edges_test`, `kernel_arithmetic_test` |
| A term or proposition is restated under binders or specialized at an argument | `shift` and `instantiate` in `substitution.cpp`, parameter substitution in `context.cpp` | `kernel_substitution_property_test`, `kernel_existential_test`, `kernel_derived_rules_test` |

`kernel_definitions_test` composes all four on a refinement with a Boolean
index and a three-bit index. It reduces an open call before and after
substitution, checks both types and compares membership under a fresh
universal binder with an independent calculation for all 128 assignments.
Swapped argument types and exhausted unfolding budgets must fail. This
finite check complements the [model proofs](#mathematical-model).

## Equality and written proofs

The propositions are equality, universal and existential quantification,
implication, conjunction, disjunction and `False`. Falsity has no
introduction rule (TCB-CORE-017). The kernel checks evidence from a
hypothesis, an elimination or an arithmetic refutation of the facts alone.
[Terms and primitives](../KERNEL.md#4-terms-and-primitives) cover integers,
floating point, observations and admitted calls. Source recursion
requires descent proofs and never unfolds as a cyclic definition.

Reflexivity decides definitional equality by normalization, which puts machine
arithmetic in polynomial normal form modulo `2^width` and comparisons in
canonical form (`SPEC.md` 7.1.1). Linear arithmetic concludes an equality or
comparison from facts whose evidence it checks, by checking a certificate
against the integer constraint system it states for them (`SPEC.md` 7.5). It
concludes `False` when the certificate refutes the facts alone, and falsity
elimination then closes any goal from that (`FOUNDATIONS.md` 26).
Property testing checks every acceptance against an independent finite model
of the core (`tests/support/kernel`, `tests/kernel/model_oracle_test.cpp`):
derivations built rule by rule with deliberate defects, arithmetic certificates
proposed by the untrusted refutation search, and automation's evidence, each
accepted goal evaluated at every assignment of small types and at sampled
values of wide ones; and normalization, substitution and shifting, each checked
to keep a term's value. The generator exercises guarded induction and
substitution into lookup keys under binders. For each of the nineteen
rules the seeded run requires both accepted evidence and rejection of
deliberately damaged evidence. A traversal reuses each quantifier's
domain, refreshes the outer variables at every visit and charges the
same term budget for every assignment. When the body never reads the
binder, the evaluator repeats the cost of the first evaluation for each
identical assignment that fits. It evaluates a final incomplete assignment
normally. Tests compare this with explicit enumeration at each budget
boundary, including an evaluation one term short of a witness, and
exercise zero cost and counter exhaustion at the uint64 limit.
The finite oracle can find counterexamples.
It cannot prove universal claims over wide or infinite domains.
`kernel_definitions_test` also compares all 65,536 byte pairs for a
wrapping family and checks boundaries at 16, 32 and 64 bits. It checks
nested observations, different nominal carriers, signed wraparound,
all 32 parameter slots at rank 128, the last representable definition
ID and rollback on a collision at each position in a four-row expansion.

Universal elimination instantiates quantified evidence at a term. The kernel
checks the evidence against the proposition it is eliminated from, derives the
argument's type itself, and obtains the resulting proposition by its own
capture-safe substitution. Several arguments are several eliminations; there is
no multi-argument rule.

Implication introduction supposes a premise and puts it in the kernel's own
hypothesis context; implication elimination discharges one against evidence for
it. A hypothesis is usable only where an enclosing introduction placed it, and
is restated for the binders it is used beneath. No rule anywhere admits a
premise on its own.

Equality substitution transports evidence through a proposition context. It is
a genuinely new capability rather than sugar over the others: without it,
evidence for `a = b` closes a goal that already is `a = b` and can do nothing
else. The kernel performs the substitution itself - the context is given to it,
its hole type-checked against the type the equality is stated at, and the
resulting proposition derived rather than accepted. Symmetry, and rewriting in
the opposite direction, are this rule at another context; neither is primitive
and neither is inferred.

Written proof declarations added no rule of their own: `refl`, `exact`,
`apply`, `assume`, `rewrite` and `contradiction`, and the arms and omissions of
`cases` and `decompose`, elaborate into terms built from these rules.
`formal/rocq/Derived.v` states the compositions of proof `let`, `assume`,
`rewrite`, `apply`, proof instantiation, definitional conversion of an
equality, a split of `cases`, `contradiction` and `induction` with written
arms as derived rules, and proves each accepted exactly when its parts are,
and the `let`, the conversion, the split, the contradiction and the induction
sound (`KERNEL.md` 17). Automation's symmetry, definitional evidence, boolean
case analysis, contract linkage, rewriting through the motive it builds and
splitting on a selection inside a premise are stated the same way, and so are
a proof's closure over the trusted laws it rests on, the discharge of those
laws where a relative proof is used, and an omitted case's closure.

## Rechecking proof terms

Proof terms, arithmetic certificates included, have a versioned canonical
serialization: the proof evidence of one compile
(`compiler/artifact/include/cppl/artifact/evidence.hpp`, format version 1).
`cppl --cppl-emit-evidence=<file>` writes, for a compile that verifies, the
definitions the kernel admitted and every obligation and proof of a law
instance with its proposition, its trusted premises and the proof term the
kernel accepted; a compile that fails leaves none. `cppl-recheck <file>`
(`tools/cppl-recheck`) reads it as untrusted input, bounded and refused whole
unless it is canonical and of this format, kernel and core version, and checks
every proof again with the kernel alone (`TRUST.md` 32.3). An entry proven
relative to the trusted premises it lists is reported `RELATIVE` with their
names and counted apart from those proven assumption-free; a premise with no
name refuses the document (TCB-RECHECK-003). The same depth limit covers the nested implications the reader reconstructs
from separately stored premises. An explicit assumption must have a name
and a closed, well-typed statement (TRUSTED-005). Checking the identity
implication for that statement leaves the entry `TRUSTED`. A compile writes
the same bytes every time. Tests: `tests/unit/evidence_test.cpp`,
`tests/e2e/proof_evidence.sh` (the evidence of every verified fixture rechecks,
written twice and compared; tampered, truncated, foreign and oversized evidence
is rejected), the `evidence` fuzz target and its corpus,
`tests/architecture/recheck_boundary.sh` and the installed-package test.
Outstanding: a document nesting more than 256 forms is refused, since the
kernel bounds the depth of a term but not of a proof term and the rechecker
must stay within its stack. A recheck cannot show that the file holds every
obligation of its source (TCB-RECHECK-004). A function contract imported
from another unit still relies on the producing compiler and the interface
(TCB-XTU-010). Ordinary Laws can instead carry portable evidence. The
importing kernel checks it against the local goal after matching all
trusted premises to local trusted declarations. A missing or altered
premise, a circular justification and an invalid proof cannot supply the Law
(`e2e_law_exchange`).

## Kernel and compiler coverage

These rows in the [proof system table](../STATUS.md#proof-system-status) distinguish
kernel rules from the source language features built on them.

```text
row here                               layer        where the capability itself is
Dependent application of type families kernel       fixed-carrier predicate instances at
                                                    constant or symbolic indices
                                                    (DEP-001 through DEP-009)
Dedicated refinement kernel rules      kernel       refinement introduction and
                                                    elimination are ordinary propositions
                                                    the kernel checks, with no rule of
                                                    their own (RFC 0012: zero kernel
                                                    rules); see Refinement status
Kernel termination checker             kernel       structural recursion by expansion
                                                    at a concrete rank (RFC 0040).
                                                    Source recursion uses descent
                                                    obligations (Termination status).
Serialized proof certificate format    artifact     a certificate is written and read as
                                                    part of the proof term it belongs to,
                                                    in the proof evidence below
Kernel fuzzing                         test         tests/kernel/proof_fuzz_test.cpp
                                                    fuzzes every proof constructor from
                                                    a fixed seed inside the suite; the
                                                    libFuzzer targets kernel_proof,
                                                    kernel_arithmetic, kernel_terms,
                                                    kernel_certificate and
                                                    kernel_definitions have separate
                                                    oracles and replay corpora
```

## Mathematical model

The [mathematical foundation table](../STATUS.md#mathematical-foundation-status)
tracks the [executable judgments](#executable-foundation-judgments) of
`cppl-core-0.18.0` alongside their Rocq model. In `Typing.v`, `type_of` and
`valid` check terms and propositions. `type_of_inst` and `valid_pinst` relate
typing before and after substitution under binders. `Normalize.nf_sound`
proves that normalization preserves the value of a well-typed term in a
matching environment. The mechanized soundness model covers all nineteen
rules. Proving that the native implementation refines this model remains
[open](../STATUS.md#native-kernel-refinement-m7).

The calculus includes `@Z`. The `@Seq`, `@Set` and `@Map` domains use opaque
values. The obligation generator expresses finiteness, membership and
equality as propositions over observations (RFC 0036). Similarly,
[refinement typing](refinements.md#families-and-indices) uses ordinary
propositions and the existing rules for checking their evidence.

The [formal erasure theorem](../STATUS.md#proof-erasure-status) is mechanized in
Rocq. `ErasureSemantics.runtime_erasure` establishes ERASE-005 for every
ordered program with resolved contextual syntax under any fixed ordinary
C++ observation relation. This theorem has no replay or scalar-fragment
premise. The broader models around the kernel and the single-unit scalar
refinement checker in `Compilation*.v` remain `PROTOTYPE` (`KERNEL.md` 17,
`TRUST.md` 41, `tools/formal/REFINEMENT.md`). Correctness of the frontend,
Clang and generated machine code remains outside the proof.

## Replay protocols

The observation reader requires one nonempty quoted identity for each
skipped obligation. A skipped obligation has no checker verdict. Both
protocols validate quoting, byte escapes and the number of names. The
build manifest binds the shared name reader. Changing just that reader
invalidates the bundle before replay.

## Reference checker

**Reference checker (M5)** is [implemented](m5-m6.md).
`tools/formal/build-replay.sh` audits the existing
model and the replay theorems in `ReplayAudit.v`, then extracts the checker
into OCaml and links Zarith. `ReplayExecution.v` composes the existing M7
normalizer, type admission, checker frames, arithmetic builder and certificate
runner; its successful results refine the existing logical checker at the
stated fuel. This is a modeled execution, not a proof of C++ source execution.
The native kernel and proof calculus are unchanged by replay.
The differential suite uses the existing generator and kernel fuzz corpora,
canonical evidence fixtures, all proof rule and certificate constructors,
lemma rows, boundary cases and replay mutations. The
[integration run](m5-m6.md#model-and-reference-checker) compared 260,110
samples, including 241,871 from eight stress shards.

The opt-in observation build (`CPPL_BUILD_COQ_REPLAY`) additionally records
final judgments in `automation::verify`, including rejected candidates,
explicit assumptions and the count of obligations without a candidate.
`tools/formal/replay-suite.sh` runs the ordinary suite with observation enabled
and compares the recorded judgments with the reference checker. Direct
written proof checks (including refusals), scoped premises, automatic induction,
imported Laws, resource goals and composed contracts retain their original
context and verdict. The [architecture gate](../../tests/architecture/coq_replay_boundary.sh)
inventories the compiler's checking sites. Candidate search filters proposals
before the final judgment. Publication rechecks claims already in the
inventory. Canonical artifact rechecking has separate differential tests.
The formation check in the derived library discards the proof of the closed
identity and leaves the membership goal to the kernel.
Private typed observation can retain a
nonrepresentable canonical claim without publishing it as M6 evidence.
The [observed suite and path review](m5-m6.md#observed-suite) distinguish
candidate checks from direct written and auxiliary judgments. Obligations
without a candidate count toward the total and have no proof verdict.

## Evidence publication and erasure

**Re-checkable evidence (M6)** is [implemented](m5-m6.md#independent-build-replay)
for single units and explicit build plans. The evidence recorder checks result count,
identity, goal and trust classification against the generated obligations.
Every requested evidence publication compares a separate generated claim
inventory to the round-tripped canonical document. Manifest v5 binds the
inventory, contextual source syntax and erasure record of each unit.
Unrepresentable evidence still fails publication.
Private M5 transport does not change the public parser's stack and size limits.
`tools/formal/replay-build.sh` captures the units named by a trusted ordered
plan, emits evidence and existing verification interfaces alongside their
objects, optionally links, and checks every listed proof with the extracted
checker. Its manifest binds the plan, argument files, evidence, interfaces,
objects, optional linked output, protocol and four executable identities. Verify
mode requires the manifest SHA-256 retained independently from the bundle,
checks source and dependency digests through the interfaces, and replays all
listed claims with exact verdict counts. A missing or substituted artifact
must fail, even if its replacement contains valid proofs or no proofs at all.
The manifest is not a signature and does not discover units missing from the
trusted plan or obligations never generated from the source.

**Erasure in M6 (ERASE-005, ERASE-010, ERASE-017).** Capture and verify
require `--erasure-program` to return exactly `ERASURE-CERTIFIED` with
successful exit for every planned unit, including a unit with no claims.
`ErasureSource.check_program` compares the source recorded before
projection with the selected runtime file and its plan. The extracted
checker reconstructs replacements for refinement aliases, validation
helpers and calls, dependent signatures and runtime-path proof splits.
`ErasureCorrespondence.v` covers the complete byte streams, including
variable-length replacements and directives. `ErasurePreservation.v`
proves proof-byte noninterference at fixed layout and plan, and presence
in the output of each recorded validation's call and of the validator that
the declaration it resolves to provides, also where another scope declares
the same name. `ErasureReplay.v`
connects the observed projection, report and ABI checks to observation and
scalar certification. `ErasureGrammar.v` checks the outer form of masked
constructs against the preprocessed text, with C++ literals, raw strings and
digit separators read as C++ reads them, and refuses a contextual word
before `::` (WORD-014). `ErasedExecution.v` compares a
second Clang parse of the erased program with the certified scalar unit.
The proof covers every argument list in the scalar model, including
refusal, and carries certified postconditions to the erased evaluator.
`formal_coq_erasure`, `formal_coq_refinement` and `formal_coq_build_replay`
exercise these boundaries. See [Proof erasure status](../STATUS.md#proof-erasure-status)
and [TRUST.md](../TRUST.md) for what remains open.
