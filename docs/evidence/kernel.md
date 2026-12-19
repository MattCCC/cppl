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

The guarded form of rule 15 and the observation at a key (RFC 0036,
core/kernel 0.15.0 to 0.17.0) are `PROTOTYPE`. Type families are no kernel type:
an indexed refinement, its symbolic indices included, reaches the kernel as the
predicate of its instance, which is why "Dependent application of type families"
stays `NOT STARTED`.

`KERNEL.md` states each rule with its side conditions exactly, and how far they
are mechanized. The two mechanization rows are `PARTIAL`: a Coq model of the
checking judgment (`formal/rocq`, KERNEL.md 17) proves that whatever evidence it
accepts establishes a true proposition, relative to two stated premises,
normalization preserving meaning and the arithmetic translation being exact;
discharges both for models of the kernel's normalization, its arithmetic
translation and its certificate checker (`check_sound_closed`), leaving only
conditions on the interpretation and the definitions; and proves, with no
premise, that rules 2 to 8 and 10 to 15 cannot establish `False`. It covers
the mathematical integers `@Z` of `cppl-core-0.11.0`, exact where a machine
type wraps, with no new premise (`z_exact`, `z_typing`), and states `@N` and
the conversions between the machine integers and `@Z` as obligations lower
them (`Domains.v`), and the compositions of rules proof statements elaborate
to as derived rules, each accepted exactly when its parts are (`Derived.v`).
It rests on no axiom.
The C++ kernel is not proven to implement the model, so it stays in the logical
TCB (`TRUST.md` 41).

## Equality and written proofs

The rules act over propositions built from equality, universal quantification,
implication, conjunction, disjunction and `False`. `False` has no introduction
rule (`TRUST.md` TCB-CORE-017): evidence for it comes from a hypothesis, from an
elimination, or from linear arithmetic refuting its facts with no goal taking
part (core/kernel 0.8.0). The kernel's terms are variables,
machine-integer literals, applications of admitted definitions, observations of
an abstract value (at a constant position, at an index that is itself a
term, or at a key of the type a lookup names), and primitives: wrapping addition, subtraction and multiplication, the
six comparisons, boolean negation and selection, and those of RFC 0019:
representability of an exact sum, difference or product, truncating quotient
and remainder, and integer conversion. It admits no recursion, which
is why it needs no termination checker of its own yet (`SPEC.md` 22.2, 22.4): a
recursive verified function terminates by its measure's descent obligations,
which the kernel decides as ordinary propositions, and is never admitted as a
definition it could unfold.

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
deliberately damaged evidence. It is `PARTIAL` because the model's carriers are finite
and wide types are sampled, so a finding is a defect while its absence proves
nothing.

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
Dependent application of type families kernel       source applications lower to ordinary
                                                    predicate instances at constant or
                                                    symbolic indices. See Refinement
                                                    status and DEP-001 to DEP-007.
Dedicated refinement kernel rules      kernel       refinement introduction and
                                                    elimination are ordinary propositions
                                                    the kernel checks, with no rule of
                                                    their own (RFC 0012: zero kernel
                                                    rules); see Refinement status
Kernel termination checker             kernel       the kernel admits no recursive
                                                    definition, so it has none to check;
                                                    verified functions' termination is
                                                    checked by descent obligations the
                                                    kernel decides (Termination status,
                                                    IMPLEMENTED)
Serialized proof certificate format    artifact     a certificate is written and read as
                                                    part of the proof term it belongs to,
                                                    in the proof evidence below
Kernel fuzzing                         test         tests/kernel/proof_fuzz_test.cpp
                                                    fuzzes every proof constructor from
                                                    a fixed seed inside the suite; the
                                                    libFuzzer targets kernel_proof,
                                                    kernel_arithmetic, kernel_terms and
                                                    kernel_certificate (tests/fuzz) put
                                                    the same model oracle to inputs no
                                                    one chose, replayed over their
                                                    corpora in every build
```

## Mathematical model

The [mathematical foundation table](../STATUS.md#mathematical-foundation-status) covers the theory in `FOUNDATIONS.md`,
`SPEC.md` and `KERNEL.md`, not the implementation: `Refinement typing` and
`Inductive reasoning` here are the formal accounts, and the implemented
capabilities of the same names are under Refinement status and Case analysis
and induction status. The four exact-calculus rows are `SPECIFIED` for the core
the kernel implements, `cppl-core-0.17.0`: `KERNEL.md` states its types, terms,
typing, substitution and shifting, normalization, rules, arithmetic translation
and certificate checking exactly, `@Z` among the types. The `@Seq`, `@Set` and
`@Map` domains are no types of that core: their values are opaque, and the
obligation generator states their finiteness, membership and equality as
propositions over observations (RFC 0036). The mechanized soundness model
is `PARTIAL`: the checking judgment, normalization, the arithmetic translation
and certificate checking are mechanized, at the machine integer types and at
`@Z`, and the checker is proven sound with no premise about normalization or
arithmetic (`KERNEL.md` 17); `@N`'s membership and obligations and the
conversions into and out of `@Z` are proven to mean what they state; the C++ kernel
is not proven to implement the model.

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

**Reference checker (M5):** `PARTIAL`, with the executable and test
integration implemented. `tools/formal/build-replay.sh` audits the existing
model and the replay theorems in `ReplayAudit.v`, then extracts the checker
into OCaml and links Zarith. `ReplayExecution.v` composes the existing M7
normalizer, type admission, checker frames, arithmetic builder and certificate
runner; its successful results refine the existing logical checker at the
stated fuel. This is a modeled execution, not a proof of C++ source execution.
The native kernel and proof calculus are unchanged by replay.
The differential suite uses the existing generator and kernel fuzz corpora,
canonical evidence fixtures, all proof rule and certificate constructors,
lemma rows, boundary cases and replay mutations. Eight default stress shards
add at least 236,000 inputs to the 13,500 baseline generator inputs; these
are configured cases, not a record of successful execution.

The opt-in observation build (`CPPL_BUILD_COQ_REPLAY`) additionally records
final judgments in `automation::verify`, including rejected candidates,
explicit assumptions and the count of obligations without a candidate.
`tools/formal/replay-suite.sh` runs the ordinary suite with observation enabled
and compares the recorded judgments with the reference checker. Direct written
proof checks (including refused proofs), automatic induction and composed
contract checks are recorded at their original context and verdict. The
architecture gate inventories direct compiler checking sites. Speculative
search is not a published obligation judgment; canonical artifact rechecking
has its own differential tests. Private typed observation can retain a
nonrepresentable canonical claim without publishing it as M6 evidence.
The coverage review still requires a successful observed suite. An obligation
with no candidate is accounted for,
not claimed to be a rejected proof or an independently proven proposition.

## Evidence publication and erasure

**Re-checkable evidence (M6):** `PARTIAL`, with single-unit and explicit
build-plan replay implemented. The evidence recorder checks result count,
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
of each recorded validator and call in the output. `ErasureReplay.v`
connects the observed projection, report and ABI checks to observation and
scalar certification. `ErasureGrammar.v` checks the outer form of masked
constructs against the preprocessed text. `ErasedExecution.v` compares a
second Clang parse of the erased program with the certified scalar unit.
The proof covers every argument list in the scalar model, including
refusal, and carries certified postconditions to the erased evaluator.
`formal_coq_erasure`, `formal_coq_refinement` and `formal_coq_build_replay`
exercise these boundaries. See [Proof erasure status](../STATUS.md#proof-erasure-status)
and [TRUST.md](../TRUST.md) for what remains open.
