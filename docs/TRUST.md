# CPPL Trust Model

**CPPL - Trusted Computing Base and Assurance Boundaries for C++L**

Status: Normative trust specification

## Mathematical schema correspondence

[RFC 0050](rfcs/0050-typed-law-replay.md) adds the typed certificate
decoder, scope, signature, substitution and sufficient-condition checks
in `compiler/artifact/src/evidence_schema.cpp`, `evidence_schema_types.cpp` and the private schema
reader, definition, inductive, quantifier and scalar checks to this boundary.
Native replay and the emitter for extracted replay share these checks.
The extracted checker independently aligns the goal with decoded
propositional declarations and flat rigid calls under parameter
equations. It checks paths and substitutions in those fragments.
It also splits a `bool` Law over propositions and predicates of `bool`
values into its cases again, recomputes the guards in scope for reads
in formulas and decides a direct Law over finite indices
linked by the equations of their values.
For a bound involving another read, the replay driver applies the
extracted `gcheck` at each read depth. It checks the reads inside a
bound before treating the bound as a condition, in the same lexical
scope. Two occurrences of the same read may use different positions
of the same condition. The driver omits the witness from operand
identity only. It checks each guard position in that fragment. For
direct sequence bounds and map memberships it also checks the position
of a named premise or branch condition against its own scope. Only earlier
named premises are available, at their original indices. Each branch adds
one position, whose second arm proves the negation. The decoder projects
the selected condition to a matching atom for `gcheck` only when both the
collection and the index agree. For SCHEMA-011 transport of an exact-size
parameter the driver checks ordered equality of the declared and requested
lengths over literals, variables, sums, products and sizes of sequence
parameters. It checks declared operands against their natural or sequence
sort without commuting or evaluating the expressions. Each subsequent transport
starts at the preceding destination. Named, case and guard positions are
checked separately. Operand identification, local binder types, other transports and
reductions outside the helper fragment still require the native reader.

For SCHEMA-011 and SCHEMA-068 the native scalar reader checks the
transport type again before reading its size as the destination index.
The same rule applies in the extended scope of an existential index.
`TypedLawReplay.transport_checked` establishes this observation for a
typed sequence and an equality of its lengths. Linking those hypotheses
to the decoded source and its in-scope witness remains part of the
correspondence boundary. No new kernel premise is introduced.

The extracted checker decides a direct Law that concludes the equality of two sequences
(`sequence_check`): their sizes and their reads below both sizes must be
equal by its premises. When both lengths are zero, no reads are
required. The extracted `sequence_empty` checks paths from both lengths
to the slot the decoder assigns to the natural literal zero. Its
soundness theorem assumes that slot denotes zero and the decoded facts
hold. Under universal natural binders the checker also uses
equations of sequences or sizes whose terms refer only to the outer
context. Instantiating each binder at zero preserves those equations.
The replay driver also projects conjuncts and applies implications guarded
by supplied proposition slots, including chains. When all the premises
are positive rules over these slots and sequence equations, an implication
with a missing guard supplies no fact. With other premises the native
reader may have further ways to establish the guard and retains responsibility
for those cases. An equation that depends on a bound natural or a universal
over a type without a known witness can also leave the Law to the native
reader alone.

For a direct finite listing, premises can use truth, proposition slots,
conjunction, disjunction, implication and equivalence. A map with rigid
keys and natural values also requires one reflected key decision. The
driver checks it inline or through one definition, preserving its place
among the other premises and using its function slot to distinguish it
from their proposition slots. It recognizes an existential sequence,
a universal key and an
existential index guarded by the sequence length. It checks the source
carrier and each premise slot. The extracted `pure_check` compares the
reduced goal with the same premises implying truth, including repeated
uses of a proposition. The extracted `CollectionTerms.listing_check`
checks the slots used for membership, length, index and result.
`listing_check_sound` assumes the decoded domains are finite
(SCHEMA-014). `covered_reads` proves that coverage by a list is equivalent
to coverage by its bounded reads, including for an empty key type.
The native reader handles other premise forms and applications.

For collection constructors in statements, ordinary `forall_elim`
arguments and definition bodies, the replay driver checks the unary
binders and segment count before reducing observations. It moves local
indices when comparing a segment length with its bound. For predicates
with resolved read operands it checks that membership and equality
constrain the bound key independently of that key. The comparison
includes binder-free scalar and collection helpers in the supported fragment.
`CollectionTerms.domain_check_sound` proves finite coverage from
the decoded atoms, including the premise that a fixed source collection
is finite. The decoder remains responsible for the slot and occurrence
checks. The native reader checks types, decidability, witness resolution
and comparisons outside this expansion fragment (COLLTERM-001 through
COLLTERM-003).

The extracted checker decides an `induction` or `instance` edge again, after the
`intro` and Law steps before it, when the context, the premises and
the terms are in its first-order fragment (`terminal_check`). Outside
that fragment, such as a term that reads through a witness or an
instance that the reader compares after computing at its terms
(SCHEMA-074), the native reader alone decides the edge.
It decides a Law over the quotients of its definitions block again
(`quotient_check`): the earlier typed Laws, whichever reading proved
them, must state the relation an equivalence and each lift used
independent of the representative, and a quotient value may be observed
only by equality and its lifts. It decides the places of these values in every
node. A lift, a relation or another node that it cannot state in its fragment
leaves the rest of the Law to the native reader alone.
The private decoder and the binding to the original source remain
part of the correspondence boundary. A typed entry must be
assumption-free. The reader reconstructs the obligation
and checks the structural restriction for abstract tokens. For concrete
scalar sequents it reconstructs the entire first-order goal, including
nonnegative domains, quotient relations and lift bodies. It checks all
three equivalence entries and every referenced independence proof in
order. The extracted checker also requires `scalar_goal` for this variant.
No token or uninterpreted call is available in that fragment.
The Rocq theorem uses the actual kernel proof judgment with arbitrary
atom interpretations. It does not prove that the native decoder implements
this judgment or that every source token was translated correctly.
No solver result, digest or cache entry is proof authority.

For [selected instances](rfcs/0050-typed-law-replay.md#selecting-instances-of-quantified-premises)
the untrusted producer chooses universal premises, candidate arguments
and intermediate equality terms. The common native reader in
`evidence_quantifiers.cpp` reconstructs each consequence. It can project
a premise through conjunctions only. It checks totality, the exact
domain after each substitution and the scope of every argument. It
keeps the original hypotheses and the antecedent of every implication.
An equality chain creates an obligation for every adjacent pair with
the original endpoints. A numeric application with universal prerequisites
opens each conjunct in a separate context and requires all their proofs.
The Rocq result `selection_execution_sound` assumes the decoded
substitution and the sufficient goal correspond to the declaration.
For a direct `focus` selecting one variable at a rigid universal
implication, `selected_variable` independently reconstructs a fragment
of that substitution. The replay driver shares atom identities across
the premises, instance and conclusion. The extracted `pure_check`
compares the result with the kernel goal. This covers the key
specialization in `map_put_commutative`. It relies on the decoded
domains and the interpretation of guarded reads. Other selections,
including calls as arguments and chains with intermediate terms,
still rely on the native reader for correspondence.

[RFC 0052](rfcs/0052-finite-index-domains.md) uses this same boundary.
The reader checks each substituted bound and regenerates the lower
and strict upper guards of a scalar index witness. The existing kernel
checks the witness and the property at that witness. In the extracted
execution model `finite_execution_sound` connects these checks to the
finite domain after the actual premises have been discharged. The
selector remains untrusted. Neither an empty domain nor a successful
check of a different bound grants evidence.

The ordered telescopes and dictionary equations in
[RFC 0051](rfcs/0051-family-and-structure-telescopes.md), collection
observations in [RFC 0053](rfcs/0053-parametric-collections.md) and
Euclidean remainder reductions use this same correspondence boundary.
Both replay paths reconstruct the obligations. Their common native
reader checks field identities, permutations, guard scopes, reflected
decisions and the contexts of remainder occurrences. The Rocq results
establish the semantic implications given that correspondence. They
do not establish a refinement theorem for the reader's C++ code.
No added assumption grants a decision on an arbitrary proposition,
an algebraic law, an inhabitant or an imported theorem.

For direct comparisons of set or map parameters with universal
membership premises, the replay driver also decodes both directions
of inclusion at the bound key. It opens leading universal quantifiers
and implications in the conclusion, retaining the scope in which
each premise was introduced. Reusing the key slot for a later collection
does not make it available to the earlier premise. The extracted `CollectionTerms.set_check`
requires both directions for the same pair. Its soundness theorem
establishes pointwise equivalence of membership (SCHEMA-060).
For maps the native reader additionally requires equal reads wherever
both maps contain the key. Each read may use its own membership guard
(CXXTYPE-016). In this guarded fragment, the extracted
`CollectionTerms.map_check` uses `set_check` for the domains and requires
read agreement on that pair. The driver also accepts an equation of
total branches when each true arm reads the map tested for membership
at the bound key. Only the values at present keys matter for this
step (`TypedLawReplay.collection_map`). Both soundness theorems assume
each decoded fact holds. The correspondence of the decoder to the
source and the treatment of other premise forms remain outside them.

The collection terms of [RFC 0068](rfcs/0068-collection-terms.md) extend
this boundary. The typing judgment in `evidence_collection_terms.cpp` and
the computation rules in `evidence_collection_terms_rules.cpp` are trusted;
the writer in `evidence_collection_terms_builder.cpp` is not. The theorems
of `formal/rocq/CollectionTerms.v` state each rule for the collections that
the terms denote, under the same correspondence of the C++ code with the
model. The extracted checker decides the guards of a term again. It does
not compute a term. It leaves to the native reader alone an `instance` or
`induction` edge whose Law mentions a term, and a Law over a quotient that
mentions a term over a variable or a definition.

Verification semantics `cppl-verification-28` admit these terms, and the
congruent reading of [RFC 0067](rfcs/0067-congruent-reads-in-sequence-equations.md),
in the certificate of a typed Law. In C++ they read `__builtin_expect(e, c)`
as the value of `e`. In proofs `let h = L;` keeps the premises of a Law with
its own body, and a case omitted in such a body has an identity of its own
(ARITH-019, PROOF-018, COLLTERM-001, SCHEMA-094). A compiler of an earlier
version decided none of this, so its interfaces are refused and its
proof-cache entries are ignored (TUBOUND-005, TUBOUND-013). No kernel rule or
axiom changes.

Verification semantics `cppl-verification-29` change what the reader requires
of an [equality that the premises state](rfcs/0050-typed-law-replay.md#equalities-that-the-premises-state).
The equality of two sequences needs equal sizes and equal reads below both
sizes, and no value for the reads outside (SCHEMA-060). An equation of
function values, sizes, reads or conditional values is required as itself or
by equal arguments where an assumption in force states it, and by equal
arguments alone everywhere else (SCHEMA-029). Each rule replaces a required
equation by propositions that imply it: `collection_sequence_guarded` and
`required_sound` in `formal/rocq/TypedLawReplay.v` prove both, under the same
correspondence of the C++ code with the model. The extracted checker decides
the first rule again. It leaves to the native reader a Law whose premise states
an equation under a condition. A contract proven under version 29 knows nothing
of the storage that unsafe code run by its calls may have changed
(TCB-UNSAFE-004). Version 29 also reads
SCHEMA-086 in full. A value of a typed quotient is refused as the head of a
call, as the subject or an arm of a `match`, as the result of a function and in
the type of a parameter or of a quantified variable. Version 28 stands for
both readings of that rule, because the refusals followed it without a version
of their own. An interface of version 28 is refused and its proof-cache entries
are ignored (TUBOUND-005, TUBOUND-013). Evidence names no verification
semantics. Evidence that an earlier compiler wrote is accepted as before, with
three exceptions: a Law over such a quotient value is refused, and the goal is
now another one for a Law that requires an equation which one of its assumptions
states, and for a Law that requires the equality of two sequences beside equal
sizes and equal reads below both. No kernel rule or axiom changes.

The typed certificate checks the natural offset and exact level of each
instantiated sort, ordered dictionary projections and capture-avoiding
beta substitution. Numeric offsets and closed levels are bounded at 255.
Symbolic bases range over arbitrary natural valuations. Exhaustion refuses
the application. Imported proof candidates must match the entire locally
reconstructed declaration, including its earlier proof references. They
carry no definitions or trusted premises. The consuming kernel checks
the evidence before publication.

Under [RFC 0049](rfcs/0049-parametric-laws.md) the correspondence
boundary includes the general Law elaborator. Rigid sort identity must
be checked before any numerical labeling. For each source valuation
the observations have to fit the same finite graph at every call to
a given function. All its keys must be present. The compiler checks
the resulting universal obligation with the usual kernel and keeps
each instantiated premise. Independent replay certifies the projected
claim. It cannot alone detect an incorrect lowering of the source.
The separate Lean and Rocq checks in `tools/math/ports` concern
mathematical representation. Compiler correctness remains a separate obligation.
No acceptance rule, trusted assumption or external theorem is added.
Offline specialization grants no evidence for a general claim.

This document defines the **Trusted Computing Base (TCB)**, trusted-assumption model, correspondence obligations, runtime trust chain, artifact trust rules, and assurance-reporting requirements of C++L.

It answers one question:

> What must be correct, and what assumptions must be explicit, for a C++L result reported as `PROVEN` to mean what it claims to mean?

CPPL currently has one language frontend, C++L, and this document covers it. A frontend for another language would need its own correspondence obligations and trust analysis; it would not inherit the C++L correspondence arguments merely by sharing the kernel or VIR ([ARCHITECTURE.md](ARCHITECTURE.md#platform-and-language-frontends)).

This document is normative for trust classification and assurance boundaries. It does **not** redefine C++L source-language semantics, grammar, or the mathematics of the formal calculus.

Language syntax and semantics are defined by [SPEC.md](./SPEC.md). The formal calculus is defined by [FOUNDATIONS.md](./FOUNDATIONS.md). Implementation structure belongs in [ARCHITECTURE.md](./ARCHITECTURE.md) and [DESIGN.md](./DESIGN.md). Supported C++/toolchain combinations belong in [COMPATIBILITY.md](./COMPATIBILITY.md). Implementation maturity belongs in [STATUS.md](./STATUS.md).

A conforming implementation MUST NOT use implementation limitations, architecture choices, status, or tooling convenience to weaken the trust requirements in this document.

---

# 1. Normative terminology and authority

The words `MUST`, `MUST NOT`, `SHOULD`, `SHOULD NOT`, and `MAY` are normative requirements.

The documentation authority is separated by subject:

```text
SPEC.md
    language meaning and normative source semantics

FOUNDATIONS.md
    formal calculus and mathematical justification

TRUST.md
    TCB, assurance boundaries, assumption provenance and trust reporting

GRAMMAR.md
    concrete syntax

ARCHITECTURE.md / DESIGN.md
    implementation structure and engineering choices

COMPATIBILITY.md
    supported C++ modes, toolchains, platforms and ABI compatibility

STATUS.md
    implementation coverage only; never normative language or trust semantics
```

If this document appears to redefine a C++L construct, `SPEC.md` governs the construct's meaning and this document governs only what must be trusted for that meaning to be preserved.

If this document appears to redefine a proof rule, `FOUNDATIONS.md` governs the proof rule and this document governs only which checker or correspondence component must be correct for its use to be trustworthy.

**[TCB-AUTH-001]** `STATUS.md` MUST NOT weaken, narrow, reinterpret, or replace a requirement of this document.

**[TCB-AUTH-002]** An implementation MAY reject a construct it cannot verify soundly, but MUST NOT accept it under a weaker hidden trust model.

**[TCB-AUTH-003]** A trust requirement remains normative even when the corresponding feature is not implemented by a particular toolchain.

---

# 2. Terms

## 2.1 Trusted Computing Base

The **Trusted Computing Base** is the set of components whose incorrect behavior can cause an assurance claim to be accepted or presented with stronger meaning than is justified.

For C++L, the end-to-end TCB is intentionally decomposed rather than treated as one undifferentiated compiler.

## 2.2 Logical TCB

The **logical TCB** contains the components whose correctness is required for a core proof judgment to be sound.

A fault in the logical TCB can cause invalid evidence to be accepted for the core proposition actually presented to the checker.

## 2.3 Correspondence TCB

The **correspondence TCB** contains the components whose correctness is required for a core proposition, storage obligation, effect fact, or proof obligation to mean what the corresponding C++L/C++ source means.

A fault in the correspondence TCB can ask a perfectly sound kernel to prove the wrong proposition.

## 2.4 Runtime TCB

The **runtime TCB** contains the components whose correctness is required for the native executable to preserve the runtime semantics about which verification reasoned.

## 2.5 Artifact and reuse TCB

The **artifact and reuse TCB** contains any component whose correctness is required when a prior verification result, imported proof artifact, metadata summary, cache entry, or pre-checked interface is reused without reconstructing and independently checking all relevant evidence from source.

## 2.6 Reporting TCB

The **reporting TCB** contains the components whose correctness is required to present assurance status and trust dependencies accurately to a user or machine consumer.

A reporting defect does not necessarily make a mathematical proof false, but it can falsely present `TRUSTED`, `UNSAFE`, `UNVERIFIED`, or `UNRESOLVED` material as `PROVEN`; therefore it is security-sensitive.

## 2.7 Trusted assumption

A **trusted assumption** is an explicit proposition admitted through the C++L trusted surface defined by `SPEC.md` rather than derived from proof evidence.

A trusted assumption is not a software component and is not itself a TCB bug. It is an explicit premise of the assurance claim.

## 2.8 Trust closure

The **trust closure** of an assurance claim is the transitive set of trusted assumptions on which its accepted evidence depends.

## 2.9 Correspondence assumption

A **correspondence assumption** is an explicit dependency on an external semantic authority or model, such as the selected C++ implementation, standard-library specification, operating system guarantee, ABI contract, or hardware behavior.

Correspondence assumptions MUST be classified and reportable where they materially affect an assurance claim.

## 2.10 Fail closed

To **fail closed** means to refuse the stronger assurance claim when required semantics, evidence, provenance, identity, capability, or dependency information is unavailable or cannot be validated.

Failing closed MUST NOT be implemented by silently replacing static proof with trust, runtime validation, `unsafe`, or a weaker theorem.

---

# 3. End-to-end assurance model

C++L distinguishes the validity of a formal derivation from the correctness of its connection to source and runtime behavior.

An end-to-end verified claim has four separable obligations:

```text
SOURCE MEANING
    the source construct is interpreted according to SPEC.md

CORRESPONDENCE
    source meaning is translated to the correct formal/storage obligations

PROOF / CHECKING
    those obligations are discharged by valid evidence under explicit premises

RUNTIME PRESERVATION
    when the claim concerns execution, the compiled program preserves the verified runtime semantics
```

A small proof kernel addresses only the third obligation unless it independently checks certificates for the other obligations as well.

**[TCB-END2END-001]** A conforming implementation MUST NOT describe the proof kernel alone as the entire TCB for a source-level or executable-level claim unless all source-to-core and runtime-preservation correspondence required by that claim is independently checked outside the trusted boundary.

**[TCB-END2END-002]** A component that can cause the checker to verify a proposition different from the proposition denoted by the source is part of the correspondence TCB unless an independent checker validates that mapping.

**[TCB-END2END-003]** A component that can cause a different runtime program to execute than the runtime program whose semantics were verified is part of the runtime TCB unless an independent equivalence checker validates that mapping.

**[TCB-END2END-004]** Explicit trusted assumptions MUST remain premises of the assurance claim. Proof derived from them does not erase their presence.

## 3.1 Assurance claim model

For trust purposes, an accepted theorem can be viewed as:

```text
Claim = (P, A, C, R)
```

where:

```text
P   proposition established
A   transitive trusted-assumption closure
C   source/formal correspondence on which P depends
R   runtime correspondence required if P is about executable behavior
```

`PROVEN` means that valid evidence establishes `P` under the explicit premises and trust closure required by the claim. It does not mean that `A` is empty.

## 3.2 Unconditional and assumption-relative confidence

A theorem with an empty trusted-assumption closure and one with a non-empty trusted-assumption closure MAY both have language status `PROVEN` as defined by `SPEC.md`, but tooling MUST expose the difference.

The following presentations are forbidden when they hide a non-empty trust closure:

```text
fully verified
assumption free
proved without trust
zero trust
```

unless those descriptions are actually true for the claim being reported.

---

# 4. TCB decomposition

A conforming implementation MUST classify assurance dependencies into the following layers.

| Layer              | What it protects                                  | Typical failure if wrong                    |
| ------------------ | ------------------------------------------------- | ------------------------------------------- |
| Logical TCB        | validity of formal derivations                    | false core theorem accepted                 |
| Correspondence TCB | source/storage semantics to formal obligations    | correct proof of the wrong source claim     |
| Runtime TCB        | preservation into executable behavior             | verified source and executed binary diverge |
| Artifact/reuse TCB | safe reuse/import of prior evidence and summaries | stale/forged result accepted                |
| Reporting TCB      | truthful assurance status and provenance          | trusted/unsafe result shown as proven       |

**[TCB-LAYERS-001]** These layers MUST be distinguished in trust documentation and machine-readable reports.

In the compiler reports the versioned `trust_model` object names the
proof authority, enumerates primitive axioms and records the five layers.
The text rendering lists the same components. The layers classify
dependencies of each kind of assurance. They do not assert that a
particular invocation linked or ran a program. A memory profile adds its
lowering and resource checker to the correspondence dependencies of the
profile claim. Resource acceptance confers no authority over a core
proposition. The artifact layer distinguishes parsing an interface from
relying on a contract. Provenance, implementation binding and the actual
claim closures remain separate fields. A loaded implementation introduces
a runtime dependency on library identity.

The logical boundary includes the native checker, its toolchain and
the C++ standard library it uses. `architecture_dependency_boundaries`
guards the standalone kernel target and `architecture_recheck_boundary`
checks the dependencies of independent replay. The report lists
responsibilities rather than binary sizes or an inventory of individual
library symbols. The shared layer selection and its renderers are
reporting TCB (TCB-REPORT-006). This classification gives no component
additional authority.

**[TCB-LAYERS-002]** Moving functionality out of the logical kernel does not remove it from the end-to-end TCB when its failure can still make a source-level claim unsound.

**[TCB-LAYERS-003]** A component MAY be removed from a trust layer only when another independently trusted mechanism checks all properties that previously required trusting that component.

**[TCB-LAYERS-004]** Tests, fuzzing, code review, static analysis and formal verification can reduce confidence risk, but do not by themselves remove a component from the TCB. Removal requires an actual independently checked boundary.

---

# 5. Logical proof TCB

## 5.1 Proof checker

The proof checker is the final authority for the validity of core proof evidence.

**[TCB-CORE-001]** The checker MUST reject malformed, ill-typed, out-of-scope, capture-invalid, or logically invalid proof evidence.

**[TCB-CORE-002]** The checker MUST derive conclusions from the formal rules defined by `FOUNDATIONS.md`; it MUST NOT accept a proposition merely because a frontend, tactic, solver, AI system, or optimization pass labels it true.

**[TCB-CORE-003]** Any primitive logical rule implemented directly by the checker is part of the logical TCB.

**[TCB-CORE-004]** Any normalization or definitional-equality procedure whose result can close a proof obligation is part of the logical TCB.

**[TCB-CORE-005]** Any substitution, binder shifting, alpha/capture handling, universe/type checking, or term typing used to validate evidence is part of the logical TCB.

**[TCB-CORE-006]** Any built-in decision procedure whose output the checker accepts without an independently checked certificate is part of the logical TCB.

**[TCB-CORE-007]** The checker MUST fail closed on malformed or resource-exhausting evidence; resource failure MUST NOT be interpreted as success.

The rules this checker implements, with every side condition, and the normalization, substitution, arithmetic translation and certificate checking they rest on, are stated for the current core version in `KERNEL.md`.

The producer may resume arithmetic translation from its own in-memory
checkpoint. The shared translation remains in the logical TCB. The
producer's checkpoint storage and selection stay outside it.
The kernel and independent rechecker rebuild the entire arithmetic system
from the facts and goal before checking the certificate. No checkpoint is
serialized or accepted as evidence.

Falsity elimination (`FOUNDATIONS.md` §26) is one of the checker's primitive rules and so part of this TCB under TCB-CORE-003. It is ex falso quodlibet, not an axiom: it concludes any well-formed goal from checked evidence for `False`, and it is sound only as long as `False` cannot be established without a contradiction.

**[TCB-CORE-017]** `False` MUST have no introduction rule. Evidence for it MUST come only from a hypothesis the proof itself introduced, from an elimination rule applied to checked evidence, or from a linear-arithmetic certificate that refutes the stated facts with no goal taking part.

Unsigned machine-integer induction (`FOUNDATIONS.md` 74, `SPEC.md` INDUCT-002, INDUCT-003) is the checker's fifteenth primitive rule and so part of this TCB under TCB-CORE-003. It concludes `forall n : T. P(n)` for an unsigned machine integer type `T` from `P(0)` and `forall n : T. n < max(T) -> P(n) -> P(n + 1)`, both of which the checker states itself (`induction_base`, `induction_step` in `kernel/src/proof.cpp`) rather than taking from the evidence, so evidence cannot weaken the step, drop its range premise or widen the hypothesis. It is sound because `T` has exactly the values `0` to `max(T)`, each reached from `0` by finitely many successor steps below the maximum, where `n + 1` wraps nothing; a signed machine type, an abstract value and an indexed domain have no principle and are refused (INDUCT-004). It is checked against an independent finite model like every other rule (`tests/kernel/model_oracle_test.cpp`) and on its own (`tests/kernel/induction_test.cpp`).

Existential introduction and elimination (`FOUNDATIONS.md` 25, `SPEC.md` 9, EXISTS-001, EXISTS-003 to EXISTS-005, RFC 0023) are the checker's sixteenth and seventeenth primitive rules and so part of this TCB under TCB-CORE-003. Introduction concludes `exists x : T. P(x)` only from a witness term `t` the evidence names, checked to have type `T`, and checked evidence for `P(t)`, the checker's own substitution of `t`; the existential is rebuilt from the restatement and compared with the goal, so a false witness leaves the evidence to establish a false instance. Elimination concludes a goal `Q` from checked evidence for the restated existential and evidence for `forall x : T. P(x) -> Q`, a premise the checker states itself (`existential_premise` in `kernel/src/proof.cpp`) with `Q` lifted past the new binder, so `Q` cannot name the witness and nothing concluded depends on which witness was used (TCB-LOGIC-004). Neither rule searches for a witness: a witness comes only from untrusted automation or written evidence, and the checker decides it. Both are checked against an independent finite model like every other rule (`tests/kernel/model_oracle_test.cpp`), with valid, invalid and malformed evidence in `tests/kernel/existential_test.cpp`.

Core 0.17.0 expands TCB-CORE-003 to recognize guarded natural induction
(INDUCT-001, RFC 0036). The checker reconstructs the exact nonnegative
guard, its binder under later quantifiers, and the two obligations from the
goal. Traversing an implication premise or dropping a different guard could
admit false theorems. `tests/kernel/induction_test.cpp` exercises both refusals.
The producer's choice of binder carries no authority.

Core 0.18.0 adds two guarded bounds to the signed remainder translation
in `KERNEL.md` §12. A missing guard would constrain the total result at zero.
Negating in the source type would wrap at the least signed value. The
checker uses checked coefficients and refuses overflow. The extra rows
change certificate positions, so replay requires the matching versions.
Source definedness obligations under ARITH-007 remain in force.

Core 0.19.0 adds rows 10 and 11 to the integer lemma table of `KERNEL.md`
§11: a value's remainder by itself is 0, and its quotient by itself is 1
where the value is not zero. A quotient row without that premise would be
false at zero, where the total quotient is 0. Stated at the signed type of
width 1 it would name a literal the type cannot hold, so the checker refuses
the row there. `IntFacts.int_row_sound` proves both rows, and
`tests/kernel/int_facts_test.cpp` exercises the refusals.

CXXTYPE-008 depends on the frontend recognizing domain tokens and the
driver protecting them before Clang expands macros. Expanding `Z` in
`@Z` can inject a comma into a macro argument and select a different
proposition. The expansion can discard the entire token. Inspecting
the final text alone would miss the change.

The driver shields domain names with a preprocessing number. It checks
entered headers against Clang's dependency list and repeats discovery
when a protected conditional can select a different header. Only the
final expansion supplies the verification input. The driver restores
protected names, including stringized copies, and refuses unprotected
domains that survive expansion. A named input stream is captured once
so every pass reads the same bytes. The driver also checks macro options
forwarded to Clang and refuses domain definitions hidden in a configuration
file. Before shielding the tokens it asks Clang whether trigraphs are
active when they could affect a domain spelling. The lexer applies that
translation before splicing and maps the offsets back to the original
bytes. A literal header name is one preprocessing token. The lexer skips
its contents in directives and header queries while still protecting
macro arguments outside the name. Verification refuses caller overlays, file remappings and explicit
precompiled inputs whose contents bypass this inspection. The kernel
cannot check preprocessing decisions. No kernel rule or assumption changes.
The integer domain suites cover these decisions with the mutations
`domain-protect-name`, `domain-protect-includes`, `domain-discarded-argument`,
`domain-conditional-argument`, `domain-no-preprocessing`, `domain-marker-required`,
`domain-config`, `domain-define-option`, `domain-splice`, `domain-header-name`
and `domain-embed-arguments`.

TCB-CORE-001 and TCB-CORE-004 now include keyed observations on the nominal
`cppl:math:lookup` domain. The checker requires the exact two-type signature
and matching subject and key. Normalization preserves the observation.
The trusted correspondence code in `contracts_membership.cpp` and
`math_collections.hpp` must encode source bounds, allowed keys, support
and equality of observations. Kernel typing of a lookup establishes none
of those facts. The extended forms introduce no axiom or solver trust.
Native source correspondence for these changes still needs independent
validation.

The mathematical integers `@Z` (`SPEC.md` 19.1, CXXTYPE-011 to CXXTYPE-014, RFC 0026) are one more integer type of the checker, `int(0, signed)`, and add no primitive rule, no former and no axiom. The kernel grows by that type and by each place that reads a type's range: typing admits it and its literals of magnitude at most `2^127 - 1` and makes `add_fits`, `sub_fits` and `mul_fits` ill-typed at it (TCB-CORE-001); normalization folds its ring operations exactly, rejecting any value past that magnitude rather than wrapping, and applies no least- or greatest-value fold to it (TCB-CORE-004); and linear translation gives its variables no bounds and its sums no wrap variable, and wraps a conversion out of it (TCB-CORE-006). Every path a machine type takes is unchanged. `@N` is not a kernel type: it is `@Z` with `0 <= n` stated as membership of its binders and parameters and owed by each `@N` subtraction and `@N(x)`, so it is correspondence TCB, with the projector's spelling of the domains in the analysis text and the bridge's reading of their operators (`compiler/frontend/src/domains.cpp`, `clang/src/domains.cpp`). The type is checked against the independent model (`tests/kernel/model_oracle_test.cpp`) and the Coq model, and is exercised by `tests/kernel/integer_domain_test.cpp` and the `z` rows of the kernel edge tables.

In `@Z(x)` and `@N(x)`, the Clang bridge evaluates `x` at its C++ type
before conversion. In particular, unary minus on an unsigned machine
operand wraps at the promoted width. A literal supplied directly to a
mathematical operator or lookup receives its sign in the mathematical
domain. The bridge preserves the magnitude of an unsigned literal above
the signed 64-bit maximum by widening its unsigned bits before applying
the sign. A negative natural literal is refused (CXXTYPE-012).

The IEEE 754 floats of RFC 0030 add the types `float(binary32)` and `float(binary64)`, two term formers, the literal `flit(F, b)` and the primitive `fprim(op, T, ts)` over sixteen operations, and the checker's eighteenth primitive rule, `float_fact`, and no axiom. A literal is well typed only when its encoding is canonical, in the format's width and a NaN only as the one NaN, so literals and the model's values correspond one to one (TCB-CORE-001). Normalization folds a primitive whose operands are literals by the kernel's evaluation (`kernel/src/floating.cpp`), a function-by-function transcription of `formal/rocq/FloatEncode.v`, `FloatCell.v` and `FloatKernel.v`, where each primitive is proven to give the encoding of the model's correctly rounded value. It uses integer arithmetic of at most 128 bits within the proven bounds, checks every bound again, and fails rather than wraps if one is left (TCB-CORE-004, TCB-CORE-008, TCB-CORE-009). Otherwise it only puts the operands of `fadd` and `fmul` in term order (`fadd_comm`, `fmul_comm`), and rewrites nothing, since no identity of the reals holds of the model. `float_fact(k, ts)` concludes row `k` of a table of 59 closed propositions at the types `ts` (`kernel/src/float_facts.cpp`, transcribing `formal/rocq/FloatFacts.v`), each proven from the semantics of `FloatOps.v` (`float_row_sound`); no `k` of 59 or more has a row (`float_row_beyond`). The goal must be the row exactly, and a row and types the table lacks are refused (TCB-CORE-003). No integer primitive, fold or linear translation sees a float: rule 9 refuses a step with a float equality as fact or goal. The evaluation is checked against the IEEE vectors of `formal/rocq/FloatExamples.v` (`tests/kernel/float_edges.tsv`), against the host's binary64 and binary32 hardware rounding to nearest even on operands drawn toward the edges (`tests/kernel/float_differential_test.cpp`), and every rule against the independent finite model, which reads a float by that hardware (`tests/kernel/model_oracle_test.cpp`). Host floating point is used in those tests only, never in the kernel. `tests/kernel/float_test.cpp` covers typing, normal forms, substitution and every row, and checks each of rows 23 to 50 against an independent statement of it and refuses it at the other format or with a premise changed. The correspondence with the Coq model is a transcription checked by review and these tests, like the rest of the kernel (TCB-META-002).

The integer lemma table of RFC 0033 adds the checker's nineteenth primitive rule, `int_fact`, and no axiom, type, term former or primitive. `int_fact(k, ts)` concludes row `k` of a table of twelve closed propositions. The admissible type depends on the row (`KERNEL.md` 11). The rows cover products, quotient bounds, reconstruction from quotient and remainder, and a value divided by itself. Reconstruction uses the wrapping operations of the core. Proving these identities never discharges a source-level division safety obligation. `IntFacts.int_row_sound` proves every row, and `int_row_beyond` excludes indices from 12 onward. The goal must be the row exactly, and a row and types the table lacks are refused as malformed (TCB-CORE-003). The transcription is checked against an independent statement of every row and refused at every other type (`tests/kernel/int_facts_test.cpp`), against the independent finite model by generated, perturbed derivations (`tests/kernel/model_oracle_test.cpp`), and its row count against the model's (`tests/architecture/formal_model.sh`); like the rest of the kernel, the correspondence with the Coq model is a transcription checked by review and these tests (TCB-META-002).

## 5.2 Primitive formal semantics

Primitive formal operations used by the checker must correspond exactly to their definitions in `FOUNDATIONS.md` and, where they model C++ operations, to the C++ semantics admitted by `SPEC.md`.

This includes, where applicable:

```text
machine integer constants and widths
wrapping arithmetic primitives
representability, truncating division and integer conversion primitives
comparisons
IEEE 754 binary32 and binary64 values and their canonical encodings
floating-point arithmetic rounded to nearest, comparison and classification
Boolean representation used by the core
equality and substitution
quantifier binding
logical connectives
abstract observation terms
indexed observation terms
mathematical-domain operations
termination/well-foundedness primitives admitted by the core
```

Indexed observation (`FOUNDATIONS.md` §45) places its typing, substitution, congruence and structural identity in the logical TCB. It introduces no axiom and no reduction rule: the observation is uninterpreted, so it admits no proposition congruence does not already justify.

**[TCB-CORE-016]** The checker MUST NOT admit injectivity or extensionality for an indexed observation. Equal observations MUST NOT prove equal indices, and equality at every index MUST NOT prove equal subjects, unless the formal model explicitly introduces such a principle.

**[TCB-CORE-008]** The checker MUST NOT use host-language overflow, undefined behavior, locale, address identity, pointer identity, floating host arithmetic, or nondeterministic container order as hidden semantics for formal terms unless those semantics are explicitly part of the formal model.

Floating point is part of the formal model (`FOUNDATIONS.md` §110, RFC 0030), and the host's is not: the kernel evaluates a float primitive by the integer algorithm of `formal/rocq/FloatKernel.v` alone, proven to give the encoding of the model's correctly rounded value, and never by the host's floating-point unit. Host floating point is used only by tests that compare the kernel with it.

**[TCB-CORE-009]** Exact arithmetic used to check proof certificates MUST detect and reject implementation overflow rather than wrap silently.

## 5.3 Axioms and primitive assumptions

C++L distinguishes primitive logical rules from trusted user assumptions.

**[TCB-CORE-010]** The logical checker MUST have no hidden axiom-admission path.

**[TCB-CORE-011]** Any primitive axiom required by the formal calculus MUST be enumerated by `FOUNDATIONS.md` and represented in trust metadata as part of the calculus definition.

**[TCB-CORE-012]** User-authored `trusted law` declarations MUST NOT be silently compiled into ordinary kernel rules or hidden global axioms. Their identity and provenance MUST remain explicit.

## 5.4 Checker size and dependencies

Smallness is a design objective, not a semantic claim.

**[TCB-CORE-013]** The logical checker SHOULD minimize dependencies and mutable global state.

**[TCB-CORE-014]** Dependencies whose incorrect behavior can cause invalid evidence to be accepted are themselves part of the logical TCB and MUST be counted as such.

**[TCB-CORE-015]** A claim that the kernel is "small" MUST NOT exclude linked libraries or generated tables that participate in proof acceptance.

## 5.5 Native kernel correspondence (M7)

The chain from the pinned kernel source to the model's soundness is described
once, in [KERNEL.md](KERNEL.md#source-bound-native-kernel-verification). The
split is:

| Registered Rocq proofs | Outstanding validation | Trusted |
| --- | --- | --- |
| Parsing and elaboration of the captured source, the entry point, refinement and termination of the interpreted checker, soundness and consistency, certificate, reachability, rule coverage and integrity | The completion gate checks all statements, assumptions and semantic regressions on the release tree | The rows of `tools/formal/audit/residual_trust.tsv` (Rocq kernel, text transport, parser and semantics adequacy, standard library and primitive contracts, host compiler, single thread, stack depth), and the operating system and hardware |

Source identity rests on Git's SHA-1 blob IDs (and SHA-256 digests where the
manifest gives them); it establishes which text was reviewed, not what it does.
The Rocq equality between the decoded hex dump and the parser input checks
the quoting, file order, line splitting and final LF against an independent
read. The residual transport assumption covers the manifest and faithful
delivery of the host bytes by the filesystem, `od` and the packing script.
Both reads could agree on files different from those the compiler used.

M7 targets a universally quantified refinement from actual C++ execution to
the existing mechanized checker, not a second production checker. A native
acceptance theorem must identify the actual context, input proposition and
evidence, the execution trace, resource configuration, representation and
returned proposition. For every admitted execution, a successful native
return must imply mathematical checker acceptance at the appropriate limits
and publication of exactly the proposition checked. The proof must exclude
reachable undefined behavior; exceptions, termination, normal rejection and
model fuel exhaustion are distinct outcomes. It must not assume the very
native-to-model correspondence it is meant to establish.

`NativeUnrClosed.kernel_refined` proves this for a host that runs the text of
the pinned sources one operation at a time (`NativeUnrHost.source_host`). The
theorem has no premise. The host starts in every state in which a caller may
call `check` or `Context::define`, on every platform. What separates it from
the compiled kernel stays trusted: the reading of the text and the meaning of
its forms, the library and container operations taken as whole operations, the
timing of conversions inside library primitives, and everything below the
abstract machine. [UNR.md](../tools/formal/UNR.md) lists these assumptions with
their rows in the inventory. No component leaves the trusted computing base by
this theorem.

The stack is part of what lies below: `check` and `Context::define` need it in
proportion to the nesting of the goal, the evidence and the definitions they are
given. `NativeUnrHostWithin.start_nests` bounds the calls that wait in a run by
the depth at which the interpreter ends the call, and with room for that many no
run is stopped (`NativeUnrStopped.enough_room`). A platform that stops the thread
earlier, at any step, makes no operation undefined and no answer wrong
(`any_stop`). Trusted is that a used-up stack does stop the thread (row
`limits`): that is the guard page behind it, and for frames larger than a page
the probes of `-fstack-clash-protection`, which Apple's compiler does not have
(`docs/CI.md`).

The execution model quantifies over `NativeCxxPlatform.platform`. Its
contracts include the ABI sizes and alignments, library length limits and
capacity policy, allocator refusals and operand selection. The model uses
64-bit `size_t` and `ptrdiff_t`. Representability of the caller's arguments
is derived from their storage blocks and integer bytes. The proof of
`source_preserves_storage` covers the four arguments of `check`, including
the fields a copy would never reach after encountering an empty box.
A successful copy
still depends on the allocator. The library can reject an excessive length
before calling it. A length that it lets through, and whose bytes are more
than any object can have, ends in `std::bad_alloc` on every platform,
whatever its allocator answers (`NativeCxxPlatform.beyond_distance`):
`std::allocator` throws `std::bad_array_new_length` only where the bytes are
no `std::size_t` ([allocator.members]). libstdc++ makes the test before
`operator new`, and libc++ leaves it to `operator new`.

`NativeKernelPlatforms.v` gives x86-64 examples for libstdc++ 16 and libc++
23. The layout table covers the kernel's public allocation types and takes
a separate parameter for unlisted internal types. Growth, spare capacity,
operand order and allocator decisions remain parameters. The examples use
exact requested capacities. `tests/formal/native_platform.cpp` checks sizes,
alignments and container limits against the host library on matching
configurations. These observations cannot establish the host ABI for other
releases or certify a particular allocation trace.

The `Builder::subtract` object-code comparison depends on Clang's debug
locations, LLVM's object disassembler and the extraction of instruction
bytes. Rocq checks the decoded blocks under a restricted x86-64 semantics.
Its correspondence to the instruction set and hardware remains trusted.
The comparison requires live, accessible, aligned operands at the stated
register addresses, the coefficient or constant at offset 16, little-endian
integer storage and no concurrent access. On the direct path the stack
destination is separate from the right operand and the zero root represents
an empty table. The success path uses the output address in RBX, the
64-byte `expected` layout and its discriminator at offset 48. The trace
checks the copied root bits. The System V AMD64 replay checks
alignment, address bounds and frame separation for variable placements.
It interprets the relocated call
as a transfer to the captured `clone` symbol. PCs inside each symbol are
relative offsets. This depends on symbol resolution, an accessible stack,
a stable thread guard and valid return targets. Actual loader behavior,
faults and control-flow protection are outside the instruction model.
The overflow paths also rely on relocation of both diagnostic calls
to the scalar `operator new` symbol. The machine proof reaches the call
with a checked byte count. The six PC-relative loads additionally depend
on the object reader's section offsets, symbol sizes and relocation
addends. The byte proof checks both literals and their immediate tails
against the captured error strings. The source call sites use the same
two-word overflow decision as the replay, without requiring the source
heap to have an x86 layout. This does not place the operands of an
internal call at particular host addresses. It does not execute the allocator or establish
which allocation policy the host used. The proof does not derive the
ABI conditions from an invocation of `check`.
The direct replay stops at a nonempty clone or table loop. The extended
replay follows a linked right tree for an empty left table. It checks
registers, right-node words and destination separation on offered service
returns. The model assumes readable 64-bit words. `load_call` constructs
a valid tree placement from scanned inputs for distinct operands and
an empty left table. `containers_start` preserves live stack storage
during this construction. The layout check covers the three checker
buffer headers and the linear term node in two Clang 22 translation
units. The proofs use typed slots for the elements and require the
enclosing live block list, size limits and allocation decisions to
correspond to the host. Replay leaves calls with no acceptable return
pending. On the empty-left path, `fresh_offers` checks a zero initial
coefficient and the offered key against the input row. The additional
frame checks preserve the saved words and the two buffer headers
through constant overflow or return. They cannot establish the effects
or exception behavior of the real insert, remove and clone implementations.
With `checked_regions`, the full backing allocations and previously
reserved blocks retain their byte values at every modeled stop.
The check conservatively protects whole words at both ends of a
block. It operates on an abstract memory image and does not establish
type, initialization, access permission or pointer provenance from
the bytes. A service that returns the original bytes after an invalid
intermediate write would need a separate proof of its instructions.
The constant overflow path records the
temporary stack bytes before the handler. The caller supplies usable entry states on repeated calls.
The observation test establishes existence of a modeled history and
cannot authenticate a trace or establish pointer provenance.
For a checked right tree, `boot_agreement` relates the arithmetic
decision to repeated interpreter returns. For an empty left
table, `scan_writes` reconstructs the local grant and release sequence
from checked insert responses and erase branches. It verifies the returned
tree against the observed write addresses. `instruction_expression`
derives the arithmetic result before that check. Persistence in the
returned tree still depends on the check. The initial allocation history
and service responses remain supplied observations. On interruption,
the byte bounds for an individual store are independent of that history.
They still require the node ABI and a checked address outside the caller's
blocks. The optional `address_guard` in the publication model checks this
placement on insert replies. It can stop replay earlier and does not
establish that a native allocator performed the check. Ownership also
requires separation from live grants in the audited history and those
retained by earlier writes. An absent service
response records an interruption. It supplies no evidence of an exception
or of completed cleanup. Proving that actual
callees allocate and destroy these nodes remains open, as do the nonempty
left tree and error construction. The checker and its
acceptance rule do not consume the object-code comparison.

Where no operand of a group is moved from, `NativeCxxOperands` runs the
group in the order the platform chooses, at every nesting depth. A theorem
stated for every platform covers all of these orders. Where an operand is
moved from, the machine tries an operand in isolation, with the objects
consumed by its peers marked as moved, and then evaluates the expression in
source order. In every such group of the kernel at most one operand takes a
step (`NativeUnrOrderSurvey.counted`), and such a group ends in every order as
it ends in source order (`NativeUnrOrder.realizes_any_order`).
For numbered calls, `NativeUnrIntegratedUnits.initialization` proves
agreement with initialization at the argument position in every permutation,
including by-value defaults. `NativeUnrLambdaUnits.callback_orders` handles
named callbacks. The integrated host retains the allocator and the choice
sequence through return and unwind (`NativeUnrIntegratedExecution.execute`).
When no moves occur, ordinary C++ arguments may have observable effects.
The checker proofs still establish the stronger store check. The lemmas
`checked_sequence` and `wp_attempt` relate successful checks to execution.
`entry_argument_order` proves that every permutation of the argument
expressions in the two calls guarding publication gives the same
interpreter outcome. `read_call_order` covers direct calls with the
supported reads. `isolated_call_order` covers normal returns at a further
set of calls with one potentially effectful argument. A failed lookup
can be preempted by an exception. Reference fields are excluded from
the fixed operands. `stable_returns` also covers a group of calls with
moves. When the interpreter returns normally, every argument order
reproduces that result. The converse is open for those calls because
the interpreter separately checks the move sources. This proof does
not permit skipping those checks. For the covered calls using the fact
tables' `var` helpers, `completed_returns` uses the exact cost of each
helper. It preserves the normal return of the entire call for every
permutation when all live cells lie below the caller's counter.
`covered_returns` adds calls that read through places, including
`Box::operator*` and `Box::operator->`. The proof uses the captured
overload tables and requires a normal return of the interpreter.
An empty box can throw and a stale place can give undefined behavior.
`permuted_return` extends the normal-return result to arithmetic with
an integer literal on the right and to the captured nullary falsity
factory. The result gives no permission to evaluate an invalid shift
or overflowing signed addition.
The [call inventory](KERNEL.md#source-bound-native-kernel-verification)
counts syntactic occurrences. It establishes no reachability result.
For induction and existential elimination, `ordered_publication` proves
that a public call remains sound when each unsequenced seven-argument
call in the outer evidence frame uses a selected permutation. It also
covers refusal and unwinding. It requires no successful run in the
default order. That theorem keeps the interpreter's order in callees.
`recursive_publication` extends the result to all 19 evidence forms
and to all 23 recursive calls from `check_under`. The selection may
depend on the incoming store and counter in each frame. It reorders
argument evaluation at the seven-argument groups. The other functions
called from a frame still execute in the interpreter. In particular,
the result does not compare the allocation traces of two permutations.

The arithmetic table proofs also permit independent selections in
`float_row_at`, `float_row_from` and `int_row`. Each operand group
that uses the selection must have no moved source. Fixed groups retain
the interpreter's sequencing. `NativeKernelTableTruth` establishes
the exact optional result on return and accounts for storage
exceptions. Two orders can fail at different points.
`dispatch_order_sound` includes the dispatcher. `table_publication`
allows these selections in the outer checker frame at the public
entry for either integer or floating evidence, even when the type
list has no decoding.

`nested_publication` combines both selections throughout the
evidence tree. It follows the current store through moves in the
table helpers and through the prefix of a group that throws. The
checker selection applies to the seven-argument groups. The table
selection reaches the dispatcher, builders, twenty helpers and
three forwarding functions. Both can depend on the incoming state.
Other callees keep the interpreter order. No equality of allocation
traces across orders is assumed.

The standalone order proofs in `KERNEL.md` compare results under the
input conditions of the individual functions. For example, the indexed
reads in `fold` use the arity and the representation of the operand
vector. An index expression in a different environment could insert
into an ordered table. `agrees_on_return` requires each run to terminate
with its caller heap restored, and compares values when both return.
It allows storage failures at different requests. The Builder members
instead preserve the postconditions on their mutable state. These
results do not extend the public dispatch in `nested_publication`.
The separate `branch_publication` proof covers argument permutations
at the four direct sites in conditional elimination and induction as
well as the orders in `combined_publication`. It uses the evidence tag
in the caller's store to choose where to permute expressions. The tag
never supplies the result of a check. The same proof covers the
recursive natural guard and the predicate reached from both conditional
branches and the two induction ranges. The bound for stripping the
guard comes from the live input object. All three direct type queries
in `check_under` use the selected recursive typing frames.
`query_publication` includes the same five indexed calls during
validation of the public goal. Its validation and typing bounds come
from the input objects. These bounds do not override the depth
checks in the captured functions. `scheduled_exit` retains mathematical
replay for every context with the given definitions and proves truth
in every model of each such context. `mixed_publications` proves equality
of the published objects when both this execution and the captured
entry publish. It permits different allocation failures. Only the
captured entry has the accompanying `reachable_public_exit` proof for
every completed interpreter depth.

`live_publication` derives the recursion bound from the live evidence,
including the proofs of linear facts. All nine evidence branches that
invoke validation can select the order of its type queries independently
of public validation. `validate_among_premises` preserves the premise
stack and its generation even on allocation failure. These guarantees
apply at completion of the selected execution.

`snapshot_orders` derives the entry conditions for recorded inputs
before comparing any recorded answer with interpreter output. It
excludes undefined behavior for completed source depths and eventual
results of `system_check` under modeled allocation policies.
`publication_from_series` ties successful source replay to the guard
trace, buffer reuse and semantic truth. The model still relies on
accurate storage and lifetime observations, adequate space for a
concrete projection and coverage of the host's evaluation orders.

`NativeKernelPublicationRetry.retry_execution` derives the entry check
again at each exit without assuming that a later request starts with a
valid image. It covers the same argument places with no intervening edits.
The proof uses the modeled memory and its clock. A call plan covers the
orders implemented in the interpreter. `returned_stages` connects the
captured order to both guard calls and the constructor on shared frames.
Replaying the allocator policy on those calls does not establish that
the host allocator follows that policy or that every host unwind runs
the modeled cleanup.

`recorded_storage` derives the reservation list from each validated
event prefix. An executable sufficient bound replaces the need to supply
two disjoint stack header sites. Placement uses modeled address space.
The host must still supply accurate observations of the objects, live
allocations and array contents. The projection writes the headers and
preserves the other words. It cannot infer typed payloads from those
words alone.

`system_publication` extends this result to linear proofs at the root
and in recursive evidence. It permits choices at both admission queries
and at the conversion query reached through direct value translation
in `fact` and `refuted`. Recursive Builder calls use the fuel in the
represented receiver. `system_observation` requires caller history and
observed inputs. Successful publications agree even when the schedules
differ. The proof allows one schedule to fail to allocate while another
succeeds. `ConditionOrder` handles `truth` separately in facts and
the goal. This includes repeated product reads, `unbounded` and
`outside`. This schedule reaches 18 of 37 standalone sites.

`normal_publication` extends the result to normalization in reflexivity.
It supports choices for floating operations and literal folding, and
an optional schedule for binary integer comparisons, division,
remainder and representability. `joint_publication` also follows
`round_cell` through six floating operations and `compare_lists`
through binary integer equality and inequality. This brings the
count by caller to 37 of 37 standalone sites on the covered paths.
The proof starts with a checked caller image. Agreement requires
two publications. Another 20 direct sites preserve a normal return
under `index_bindings`, bringing the conditional count to 777 of 956.
These premises restrict the actual bindings and indexed places.
`extended_result` adds 12 sites when the environment has no binding
for `std::move` and 19 when `f` supplies the encoded format at a live
place. The conditional count reaches 808 of 956. Each extra condition
applies only to its own group. The result requires a normal return in
the original interpreter. It leaves exceptional outcomes open.

For 52 additional sites in the floating row builders, `classified_routes`
allows independent argument permutations at recognized nodes. The
result covers storage failures and agreement on successful returns.
It allows different final counters and different storage outcomes.
The format must be live, operator names unshadowed and the local type
available at ten sites. The proof constructs suitable modeled frames.
A further 16 integer sites require a live integer type of representable
width and unshadowed operator names. Five also require the local zero.
`nested_row_exits` covers the combined group of 68. The 14 further
monotonicity sites bring the nested classification to 82. The three
recursive premise sites increase the conditional normal return group
to 811. At these three sites, the modeled calls agree on every exit
under `check_setup` and a bound on the heap. This still permits a
shared undefined outcome. Eight additional sites have conditional agreement for
quantified substitution. At these sites `quantified_defined` excludes
undefined and terminated outcomes under the stronger typed input and
heap conditions. It concerns eventual interpreter outcomes. It does
not establish those conditions on reachable host frames. At eight further sites, `paired_site_result` and
`pair_agreement` classify results and exceptions with independently
chosen orders in both branches of a connective or equality. The
argument frames have to supply encoded terms or boxed propositions,
a valid traversal parameter and a fitting depth. The four additional
sites in `check_under` require live branch and binder pointers, fitting
inputs and the specified name resolution. `shared_exits` combines
these checks with the substitution and row results under their own
premises. The further 23 sites require fixed casts, resolved bit types
or signed inputs with local output addresses. The two magnitude
writes and frame release require a nonzero divisor and the modeled
fresh cells. The seven new occurrences require the corresponding
vector or local bindings, bounded rounding inputs or machine types
with live payloads. The mathematical rounding result also requires a
fine cell and the computed gap. The conversion interval proof assumes
the indicated type bindings through both expressions. Predicate
comparisons need live branch bindings. The modeled walk over
negations and the fresh local cells do not establish correspondence
of the full loop. The scale segment starts with two live successful
operands and requires fitting rows with increasing keys for its
arithmetic result. The floating implication proofs assume live
operator and format bindings, unshadowed operator constants and a
valid operand index when required. For the two integer helpers the
reference to the type must survive moving the proposition. The fresh
cells of the parameter and of the local that holds the inner statement
suffice in the modeled frame. The choices cover both calls of each
helper. The existential premise requires a live existential
proposition and goal with fitting encodings. The conversion proof
starts with a live span and a valid index and width. Row expressions
require the indicated operator bindings, type and scope checks.
The induction step and the two floating helpers move a type that they
declare for the call. These proofs need no premise about the heap, only
the names bound to cells and an unshadowed `std::move`. All 956 direct
occurrences have a conditional classification. A successful source
return gives the same result and heap or a storage failure for every
modeled outer permutation under `recorded_site` and freshness. A depth-stable
environment is also required for the finite-depth result and the
storage service witness. This witness describes a model service
decision and does not identify a host allocator event.
With the same premises, `recorded_origin` covers an outer policy
that chooses the next operand using the intermediate state and
the values already obtained. The policy is independent of depth.
The proof preserves the exact state at a throwing action and
requires a modeled service witness for the exception.
`recorded_profile` fixes a script for each starting state and policy.
It leaves argument and parameter binding interleavings open. The 110
checked sites have an exit prediction independent of source success.
A platform that serves every request which the replay itself makes
(`grants_replay`) excludes the storage failure.
These results permute the arguments of one call. The calls nested in
them run in the order the platform chooses, or in source order where
an operand is moved from. Establishing these premises for reachable
callers, safe signed conversion, exceptional paths outside the checked
schedules and correspondence to host execution remains open.

`examination_criterion` can certify the exit predicate at all depths
for one start state when the finite order check passes and a greater
depth never changes an outcome. It does not show that every reachable
state passes.

At the 23 field sites, `preflight_task_execution` also allows
reference checks to be delayed after evaluating their operands.
The proof uses the checked path names and inspections that preserve
the store or yield undefined behavior. It gives no lifetime guarantee
for the caller and does not cover interleaved value construction.
At 20 sites, `strict_execution` derives the name and preflight checks
from positive-depth evaluation excluding undefined behavior. At all 23,
`scoped_routes` derives live bindings from that condition and unchanged
operand count. Using this result to exclude undefined behavior itself
would be circular. Host reachability still needs an independent proof.

For the five checked additions of indices, `finite_index_safety`
excludes undefined and terminated outcomes at every depth for
`site_run` with `index_precondition`. Establishing these premises at
every reachable host call remains a separate obligation.
A declared vector type alone cannot exclude a map insertion.

`grouped_publication` preserves the returned state, value and published
verdict under recursive permutations of consecutive direct reference
bindings. `crossed_publication` also permits one non-span value amid
live references, with a heap counter check and restrictions on moves.
Both proofs use a checked caller image. A failed scheduling check
retains source order across the conversion. The model's example of a
reference to a future cell shows why that check matters. It does not
establish that native code can reach this state.

Immediate reference binding during evaluation is covered separately
for noninterfering direct inspections in saturated free and static
calls. Other routes to normalization, general interleavings of argument
evaluation and binding, permutations of value conversions and
unrestricted exceptional interleavings still need proofs.
`divided_publication` permits multiple groups, each subject to the
checks above. Value conversions keep their relative order.
`composed_publishes` also applies to the binder for aggregate moves
and spans. The move check uses the heap after the source write for
late references. The span check preserves any backing temporary.
Neither check establishes that native code never dereferences a
reference after its target becomes invalid.
At the 23 covered direct calls, `field_enters` derives a live reference
plan from a non-undefined result at positive depth, subject to the
local name conditions. The result is a necessary condition. It does
not imply that every reachable caller satisfies the check or that the
body is free of undefined behavior.

The parameter exchange results depend on the behavior of the body.
`address_order_observable` gives different raw pointer values when
the first parameter's address escapes. Both local cells have expired.
For the binary return theorem the names must be distinct, the
arguments must convert immediately and the selected result conversion
must be independent of the other cells. The signed arithmetic test
assumes representable inputs to the modeled function.

The separate proof for `checked_index_add` covers the five direct
calls in substitution. `plans_correct` allows well-founded choices
at nested entries with source execution at the leaves. The arguments
must encode the stated terms, propositions and indices, satisfy their
size bounds and have live storage below the fresh counter.
`request_faults` excludes undefined behavior and termination by
`noexcept` for the resulting stable modeled observations. Storage
failures can still differ. The plan selects the order of the two
parameter bindings for index addition. Other operand orders and
the host's execution of these calls remain open.

`image_execution` uses observations of integer fields, live blocks and
argument paths together with a history of caller operations. It derives
the entry counter bound and argument representations and excludes
`Undefined` and `Terminated` for the covered outcomes.
`image_acceptance` connects a captured publication to mathematical
soundness in every compatible context. `trace_publication` covers any
publication in a finite history of these calls. The history starts
with empty modeled storage. The origin of the images, the validity of
the paths and the coverage of actual C++ executions are still external
to these theorems.

`caller_exact` relates a successful `check_caller` to a live stack
and observed inputs. The check includes unused neighbors and by-value
temporaries. `checked_view` recovers the integer bytes and reservations
at the path of each argument. The supplied image still has to describe
the host's live objects, including storage owned outside the arguments.
The allocation log is checked from an empty arena. Its lifetime
numbers identify individual grants, including multiple empty blocks.
`recorded_coverage` accounts for every surviving grant in either the
selected image or its external reservations. The owner-to-lifetime
assignment and the log still come from observations. A host allocation
omitted from both is outside the check.

`allocation_acceptance` connects this image to publication.
`recorded_publications` permits changes between calls and requires
the selected lifetimes to survive each call. The proof checks a
common log for the sequence. It does not derive the log from the host
or equate the modeled allocator's choices with the linked allocator.
The separate temporary node replay counts successful reservations
before interruption. Its cleanup theorem assumes reverse-order release.

`recorded_subtract_account` relates an abstract local copy to node
placement, the loop, diagnostics and the caller's lifetime log.
It requires matching source trees, donor storage and a checker map.
The abstract copy can return even when placement fails. In this case
the proof covers a maximal prefix and its cleanup. On full placement
the log follows grants and releases for the modeled loop. Every
prefix preserves the selected owners. Result disposal restores the
external reservations in any release order. These results leave open
how host allocation failures, other library objects and enclosing
frames produce a complete log.

The constructor prediction uses a checked arena and scalar table
nodes. The modeled service enforces the arena capacity by refusing
the next request at the corresponding source clock. Success transfers
to the original service at the same depth. A capacity refusal requires
evidence that the host follows that policy. Eventual success after
retries assumes sufficient space and a service that grants every
request after a cutoff. The serial numbers and release proofs concern
the recorded events. They do not establish completeness of the host
allocator log or a retry policy for native callers.

For a checked history `service_layout_iff` characterizes when the
unchanged and capacity-limited constructor services agree on the
first refusal or successful completion. `ServiceCovered` in
`assess_replay` establishes this correspondence at every supplied
table clock. A covered attempt can still raise. The Builder and
the separately replayed loop can make different requests. The proof
identifies returned values and the loop's diagnostic phase when it
reaches that phase. It does not equate all allocation traces of
these computations, infer missing host events, or rule out undefined
behavior in arbitrary native executions.

For the separately replayed loop, `assessed_layout` derives a
minimum pool of node addresses. Competing layouts must retain the
same order of grants and drops, the same lifetime numbers and the
same initial reservations. The proof covers interchangeable table
nodes, including reuse of freed slots across attempts. It does not
move C++ objects, prove pointer validity after relocation or show
that a host allocator follows the selected placement.

The indexed lifetime log checks each returned address against its
original grant. `returned_owner_rejected` excludes a returned grant
from subsequent owner reads even if its address is reused.
`lifetime_image_exhausts` characterizes complete coverage of the
recorded live grants. This does not establish that the host recorded
every grant or supplied the true origin of a pointer. Address equality
alone cannot supply this information after reuse.

The caller replay checks recorded edits, including the structural
flag of each write and the reply to each storage request. Its
reordering proof applies to adjacent independent writes. Generation
changes that can invalidate either reference block the exchange.
`stable_inputs` checks a sufficient condition for keeping each owner
observation throughout the replay. Matching several equal values does
not identify a particular native object. The replay still relies on
the correct classification of writes and their coverage in the log.

Two consecutive store snapshots can witness many different caller
programs. A reconstructed program certifies that a connecting history
exists. It cannot identify when a borrow expired or establish what
operations a native caller actually performed. A reconstructed storage
request can consume a clock tick without reproducing a host allocation.

The source replay includes the recorded responses of normal and
exceptional calls. It compares their exit stores and payloads and
excludes undefined and terminated outcomes from a match. Exhausting
the interpreter depth can leave a call pending. The convergence proof
uses the model's supplied-input execution theorem. It gives no bound
on native stack use and does not discharge host logging, other
evaluation orders or reachable native undefined behavior.

`execution_from_stack` and `run_checked_series` allow a nonempty initial
stack. They keep the same image and arguments across the series.
Concurrent changes to caller storage remain outside this result.

`revised_from_completion` reschedules a batch of checked invocations
with independent choices for comparison and rounding. Each request
retains its input and validation image. The theorem preserves the final
caller memory and compares publications at matching positions. It does
not require the same clock, the same storage failures or two successful
returns. `obtain_trace_exact` concerns replacement of the refusal policy
with the rest of the platform fixed. It leaves the relation between
modeled requests and an actual host allocator to be established.

`routed_publication` additionally permits selected argument orders
in `induction_base`, `induction_step`, `existential_premise` and
the four substitution overloads. `traversal_inventory` counts all
43 direct calls of these overloads, including those inside a
traversal. The correctness argument uses the captured bodies and
the input objects to establish each recursive bound. It keeps
substitution overflow distinct from storage failure. This result
still uses the interpreter for other callees and for parameter
binding. It adds no trusted assumption.

For both public guards, `published_parameters` replays every order of
reference bindings and depth initialization in the actual publication
trace. This proof starts with the evaluated arguments.
`published_initializers` includes the argument expressions. At each
guard, `combined_publication` selects a permutation of the groups
that each evaluate one argument and initialize its parameter. This
works because the references name existing places and the only
value parameter is an integer literal. Other parameter initializations,
additional expressions, the remaining exception orders and the
correspondence of abstract containers with heap executions remain open.

An accepted proposition must remain exactly a checked proposition after
publication. Copy assignment of an Acceptance is transactional, including
when a recursive payload allocation throws; move transfers the whole
capability and leaves the source invalid. An invalid handle cannot yield a
proposition, a proven verdict, or a composed contract. The native move and
commit requirements are checked by type traits; the represented handle-trace
invariant is not a proof of the linked C++ object implementation.

A syntactically identical proposition can denote a different claim in a
context with different definitions. Acceptance therefore binds the exact
committed context revision; verdict and contract composition must compare
that revision as well as the proposition. Empty contexts share the empty
revision. Context copies share their original revision; every successfully
admitted definition creates a new revision. A failed admission or copy leaves
the destination unchanged. Independently reconstructed nonempty contexts and
extended contexts must recheck the evidence, even where an extension would
preserve its meaning. Tokens are local lifetime identities, never serialized
or used as semantic artifact identities. Artifact recheck also checks the
revision before publishing a status. Verdict copies commit only after the
whole premise list is copied; moving a Verdict invalidates its source instead
of leaving a proven status without premises. Concurrent mutation of one Context
and arbitrary native mutation through casts are outside the admitted API domain.
The represented trace invariant does
not establish actual shared-pointer or allocator execution correspondence.

M6 publication derives the ordered trusted premises from the generated
program, not from the verdict. Every premise must name a unique explicit
trusted declaration and match its full identity, location, name and
proposition. The exact proof to be serialized is rechecked in the final
context; explicit written evidence cannot be substituted. These checks do
not establish source-to-obligation semantic refinement.

The native-source manifest binds the reviewed source identities. The
restricted syntax and execution relations in the Coq model interpret
selected scalar, lookup, division and Builder statements. Other admitted
regions, including type and control dispatch, may still use exact source
recognition followed by a manually modeled operation. A matching blob or
source line is evidence of identity, not proof of C++ execution semantics.
Updating a source pin requires re-establishing the surrounding source and
operation contracts and rerunning the matching and proof gates.

The constructive entry and publication path is specified by
`NativeBuilderScopeExecution`, `NativeBoxHistory`, `NativePublicInputExecution`
and `NativePreparedPublication`. What they prove, audited with the rest of the
model, is that the complete pinned BuilderFuel header's admitted
scope trace restores its word counter without wrap; Box's represented live
ownership and temporal non-reuse follow from an empty heap and admitted method
steps; and the physical public-source interpreter's input representation and
native-word bounds follow from construction, rather than public hypotheses.
The prepared publication path derives its semantic Context from the existing
revision history, seeds a capability only after a successful represented check,
and resolves later reads against that same committed revision. The generated
source certificates exercise these endpoints. They do not model execution of
arbitrary linked C++ input objects, real allocator/STL/ABI behavior, or a full
compiler simulation. The universal host-native theorem and its external
correspondence obligations remain distinct; no component is removed from the
TCB by these represented-execution claims.

`NativeTypeTraversal` adds an explicit recursive type-admission walk,
including short-circuiting, the final refused node charge, and the
valueless-variant exception. `NativeLaidBoxExecution` connects ownership
transitions to complete-object layouts, checks copy placement against all
live objects before commit, and states non-revival of retired provenance
through completed operation histories. The generated source gate binds
the walk and Box header to the captured inputs. These are represented
execution claims; they do not prove the host variant/vector/string or
allocator implementation, or universal native execution correspondence.

`NativeDecimalExecution` interprets the complete captured `describe(Wide)`
body: 128-bit magnitude, decimal quotient/remainder, ordered appends, sign and
reverse-iterator result construction. Its proof establishes termination
within 39 digit iterations, unique canonical digit values, and defined completed
or exceptional outcomes under the represented byte-string operations. The
character encoding and linked string/allocator behavior remain external to this
model. This does not yet establish correspondence for every `describe(Type)`
operation or the entire types.cpp translation unit.

The physical public-entry interpreter now exposes the reached instruction
prefix, including local declaration, validation, clear, assumption declaration,
proof checking and the return boundary. The prefix invariant and publication
trace are proved from the existing represented instruction semantics. They
are not claims about arbitrary C++ source execution, or a full machine trace;
the unresolved host-native execution correspondence remains required by M7.

The frame-span path now reads the local type range through the live allocation
and element stamps before invoking represented native inference. Every successful
range read is backed by the current buffer and the observed element generation;
empty ranges do not dereference a pointer. The captured FrameBuffer allocation
count contract distinguishes the native size_t/ptrdiff_t bound from the separate
physical address-space bound. The represented relocation proof exposes a state
with both owners live and disjoint, and the raw reservation rollback releases
its temporary token without modifying the old slots, cells or layout.

The integrated host uses the kernel member layout bound
(`NativeUnrKernelMembers.fit`) and an allocator that rejects blocks of
2^62 bytes or more. At every dispatched FrameBuffer reserve or push,
`NativeUnrIntegratedAllocation.frame_length` derives both the platform
limit and the source count bound on the same execution. Correspondence
of these layout and allocator bounds with the target remains external.

`NativeKernelFrameBufferSteps.v` relates the captured source and checker
operations on a represented buffer. Reservation and push use the actual
capacity and allocation decisions at the relevant requests, including a
copy after a successful reservation. A failed operation preserves both
stores. Moves require arguments that leave the buffer intact.
`indexed_copy_step` also handles a copy from the receiver's own storage.
It requires a live in-range element that can be copied, a represented
buffer and unique heap addresses. The source reference survives a push
that fits. The checker conservatively invalidates its reference on every
successful push. The proof covers using that reference as the argument
to the push and does not justify using it after the push.
`reserve_history` derives a single checker schedule for successive
reservations of one buffer from the source run, including the first
failure. `edit_history` shares a schedule across reservations, pops,
clears and copies from a fresh subscript of the same buffer. It requires
valid indices, nonempty pops and elements that have not been moved from.
An element copy can allocate and throw after the new array has been
allocated. `shared_history` covers interleavings on represented buffers
with disjoint storage and distinct checker cells. `stacks_then_check`
constructs the two stacks from a checker state with space for its elements
and proves that a successful history can feed the captured `check_under`.
For a matching universal introduction, `enter_universal` relates the copy
from the quantified binder to entry into the recursive checker. The two
source stacks start with capacity equal to length and the caller provides
live cells for the proposition and proof.

`container_replay` covers an arbitrary sequence of these buffer
edits and borrowed-key erasures on two represented tables. It
requires distinct table owners, joint placement of the nodes,
valid buffer operations and a steady strict weak comparator on
the native key domain. The proof derives separation between buffers
and tables and supplies a common allocator schedule through the
first failing operation. The initial representations, the allowed
sequence and the comparator conditions still have to be established
at the checker call sites. Insertion, allocating comparisons and
external spans are outside this mixed history.

`published_stacks` derives the matching universal prefix and its inner
proof context from a publication of the captured checker. It constructs
fresh stores for a replay of the two passes, including capacity retained
through normal pops and `clear`. These stores have designated cells for
the arguments and two distinct stack objects. The proof does not identify
them with every possible caller layout. A replay may encounter allocation
failure even when the original interpreter call published a result.
`published_policy` places both push sequences, validation, clearing and
checking under one schedule. For a fixed choice of operand orders and
trials, `replay_public` proves that rescheduling a returning public call
on its original storage gives the same state and result or a storage
failure with all caller arguments intact. This conclusion relies on the
checked absence of storage failure handlers in the functions executed at
the checker level. It does not cover the heap interpreter's cleanup
handlers.

`published_execution` recovers the actual parameter locations and stack
generations used by the interpreted public call. `published_capacity`
derives the maximum binder storage needed across the validated formula
and relates a reconstructed array of that capacity to the original
`check_under` frame. In `published_buffers`, the captured methods
execute the goal's full sequence of binder pushes and pops on a
separate source heap. On success the same array survives `clear`
and supplies the evidence prefix at that frame.

`published_intervals` places the stack operations in the allocator
intervals of the two interpreted guards. Both projections use one
policy that leaves all other requests unchanged. A projection can
throw, and the proof covers the completed prefix and the failing
push. The full public call and its guards can be replayed separately
under that policy. Their normal results agree with the originals.
The [kernel proof description](KERNEL.md#source-bound-native-kernel-verification)
describes the scope of this replay.

`published_facts` covers the storage operations of a linear step at
the root or below matching universal introductions. The fresh heaps
place the local buffer and the proof in cells 0 and 1. A span constructed
from a null pointer and a zero size needs no backing cell. The marker
for this case cannot designate a readable or writable object. Even an
empty view of a retired array still fails the lifetime check.
The two consumers use the same list of facts and certificate. Their
translation and refutation calls can fail independently. The proof
establishes the model judgment for each successful refutation.
That replay leaves out the recursive checks between copies.

For a linear root, `linear_root_sound` proves a separate result on
one fresh heap. It checks the raw goal and each fact, including the
recursive call before each copy. Its success implies model acceptance
and semantic truth without a prior publication. Its context stacks
and nested checker calls still use checker primitives. The projection
retains a boolean decision, omits diagnostic construction and starts
with its own allocator counter. Equality of its decisions, exception
order and allocation requests with the public run remains open.

`linear_public_sound` runs the projection with the caller's argument
bindings and initial counter. On every exit it restores the caller's
storage. The captured fact buffer can coexist with both checker stacks,
and the goal and the proof may share a root. For a publication,
`published_linear_policies` connects the projection to the actual state
at the public call to `check_under`, including under rescheduling when
the public entry returns. It leaves open equality of the two decisions,
diagnostic effects and first failure within the branch. This proof
introduces no kernel rule or axiom.

Open work includes the first exception across the whole run, other
evidence paths, external arguments and moves, spans across mutations
and the joint history of buffers, tables and other objects.
The linked allocator and the adequacy of the lifetime model remain trusted.

The OrderedTable step proofs relate a live tree to a map in a checker cell.
`erase_history` checks the whole sequence from the initial key references,
which must be outside the table. It preserves their values, the placement
of surviving nodes and the relation between the two stores. The order must
be pure, stable with depth and a strict weak order. The unsigned index
instance discharges these requirements. For keys borrowed from a second
table, `erase_borrowed` derives the separation of the keys from the
receiver's writes. It requires distinct roots, distinct checker cells
and a joint placement of both tables' nodes. `shared_owner_excluded`
shows why separate checks on each table alone would allow a shared node.

`subscript_borrowed` uses that joint placement for `operator[]`.
It preserves the donor and relates the two returned references by
their row and contents. Insertion invalidates old checker references,
including an old reference whose index now denotes a different row.
With independent schedules the checker may refuse a row after the tree
operation succeeds. `borrowed_replay` derives a schedule for that one
operation from the source grant. It routes the checker request to the
exact source request and leaves unrelated counters unchanged.
`subscript_write` proves agreement of both stores for a supplied value.
`paired_write` preserves the block assignment. After insertion the
assignment can be extended given a disjoint block large enough for the
members. For a represented pair of maps and a given right operand,
`paired_subtract` derives the stored value and overflow result from
`subtract_wide`. Given the zero row and its borrowed key, `erase_zero`
proves its removal.

`copy_then_subtract` now runs the copy constructor and checks candidate
addresses for its new cells. For the two tables, `grant_iff` proves the
exact byte and alignment conditions under which the allocator preserves
a platform grant. `subtract_composed` derives the operands from the
represented rows and replays the loop, zero removal, both overflow
exits and allocation unwinding. Agreement with a successful captured
Builder result allows an independent allocation failure in the replay.
`copy_then_report` includes the two overflow diagnostics. It evaluates
the resolved error call and return conversion and allows string
construction to throw before the local copy is destroyed. The checker
replays the text request without changing the earlier row decisions.
`copy_automatic` places fresh constructor cells against the donor and
reserved blocks. Subsequent requests search the gaps between live
blocks. The search is complete for the modeled node layout. A successful
abstract copy with no room for its nodes has no corresponding placement
under those reservations.

`subtract_image` derives the scalar ranges, donor block assignment
and remaining reservations from a supplied image containing both
expressions. It checks the capacity and alignment of donor nodes
separately from the requirements for a map row. The theorem needs
the two represented trees and the corresponding checker map.
`observed_subtraction` constructs that map locally and connects a
successful captured return to the projection. Every completed depth
in the interpreter preserves the arguments, including on an exception.
`placed_subtraction` uses a sufficient capacity test to rule out
placement failure after a successful copy. These results still allow
independent allocation failures. They do not establish that the image
records every live allocation, that the host allocator makes the
modeled decisions or that the enclosing callers always supply these
representations.

For whole expression arguments, `check_inputs` recovers the source
trees from the supplied heap and rejects inconsistent parent links,
row order, heights, storage or sharing. `checked_replay` needs a
successful check and a successful captured return. It no longer needs
the caller to provide tree invariants. The result for repeated calls
compares each success with a replay on the supplied heap snapshot.
It leaves open the correspondence between that snapshot, the byte
image and actual host memory across calls. For a borrowed interior expression,
`borrowed_offsets` locates both the scalar observations and the allocation
requests within the supplied stack. `check_nested` tests generation,
full path, row order and tree ownership. `nested_replay` reconstructs
the donor interval and surrounding reservations in that image.
`nested_history` preserves these checks across repeated attempts.
These results require an image of the supplied objects. Correspondence
with all live native storage, including omitted objects, remains open.

`stack_replay` includes other initialized caller cells in the image
for two whole borrowed arguments. The proof derives the reservation
list in cell order from the supplied image. It covers the allocations
of each represented caller cell. Whether that stack and image account
for every live host object and allocation remains a premise of native
correspondence.

For the three typed maps in a Builder, `builder_lookups_at` relates the
checker member lookup and tree search by row number. `compared_builder`
uses the captured comparator for both searches, including the two
directions of comparison in the tree. Each search preserves its store
on a comparison exception. The proof gives the same row if both return.
Their sequences of allocation requests and their failures may differ.
The proof of `builder_storage_search` uses a supplied caller image
and a rooted, balanced tree with matching rows. It identifies each
hit by its allocation index after accounting for the storage of the
keys and values. The proof requires the node members to fit those
blocks. At a direct map field, the machine proofs preserve the
enclosing owner image through insertion and erasure. Insertion requires
a checked payload, a row grant and a successful platform request.
The post-comparison heap must still contain the target rows and satisfy
the image check, including after any value construction. The physical
layout proof for replacement permits reuse after release. It does not
establish an in-place assignment by the host. Preservation of the tree
representation through these changes, the history of requests and
exclusion of stale uses on all reachable paths remain open.

For a map copy, `borrowed_copy_entry` preserves prior views of the
caller. The placement proof assumes supplied blocks for the contents
of keys and values. The physical node search is complete for equal
node sizes and fixed live blocks. The link to the interpreter requires
a copyable value, sufficient room for actual child requests and the
platform's allocation decisions. Source tree allocation and unwinding
at every call site and correspondence to host allocation remain open.

The represented heaps and containers use mathematical tokens, ordered
values and explicit lifetimes. The correspondence to the actual C++ object
model, iterator/reference validity, allocations, STL and exceptions must
be established for all reachable operations. Actual compiler, ABI and
machine-code correspondence, and the trusted host capture/transport and
build configuration remain within the applicable trust boundaries. The
ordinary semantic-model hypotheses of the existing logical soundness theorem
are not removed by M7. No extra axiom or external solver is an authority for
M7's intended mathematical proofs.

The interpretation of C++ the correspondence is stated over is itself a
definition, and a theorem about it is worth no more than its agreement with
ISO C++. That agreement is tested, not proven: within stated bounds, against
a reference written from the standard and against compiled code. A separate
audit checks that each registered theorem has the statement required of it,
with premises that can be met and no unrecorded assumption. Both are described
in [NATIVE_VALIDATION.md](../tools/formal/NATIVE_VALIDATION.md); what remains
trusted is listed in `tools/formal/audit/residual_trust.tsv`.

Finite native captures, differential testing, sanitizers, source recognition,
model-level soundness and `Print Assumptions` are separate evidence. Even a
closed model theorem does not prove that native execution realizes its
premises. No native TCB component leaves the trust closure until the relevant
implementation correspondence is proved and audited; M5/M6 replay remains
independent of this obligation. Current evidence and remaining obligations
are recorded in [STATUS.md](STATUS.md#native-kernel-refinement-m7).

---

# 6. Untrusted proof producers

The following components SHOULD be treated as untrusted proof producers whenever all output they produce is independently validated before it contributes to `PROVEN`:

```text
tactics
proof search
rewriters
simplifiers
automation
SMT/SAT model search
AI-generated proofs
AI-generated code
proof repair tools
IDE quick fixes
counterexample generators
optimization of proof terms
```

**[TCB-PRODUCER-001]** A proof producer MAY be outside the logical TCB only if every artifact capable of establishing a proposition is checked by the logical TCB or another explicitly trusted checker before use.

**[TCB-PRODUCER-002]** A proof producer MUST NOT be able to mark an obligation discharged by returning a Boolean success flag that bypasses evidence checking.

**[TCB-PRODUCER-003]** If an automation engine is trusted directly, it becomes part of the appropriate TCB and that direct trust MUST appear in the trust report.

The arithmetic refutation search (`compiler/refutation`) proposes certificates
for automation and written contradictions. The kernel states the constraint
system and checks every certificate. A failed or exhausted search supplies
no evidence. Before it combines every pair of rows, the search substitutes each
equality the system states for one of its unknowns, and it combines every pair
only where a substitution would leave the core's integers or the rows outgrow
its bound. That changes which certificates it finds, never what the kernel
accepts: a wrong substitution would yield a certificate the kernel rejects, and
the claim would stay unproven (`unit_refutation_test`, `e2e_linear_equalities`).
Where its search refutes nothing, it searches again pinning first each wrap of
a comparison the rows leave a single integer, which changes the order of its
cases and, likewise, never what the kernel accepts (`unit_refutation_test`,
`e2e_settled_refutation`).

For a written contradiction the compiler first attempts a direct linear
refutation. When that yields no certificate, the untrusted producer may
propose a proof that the named equality implies `False` under the original
binders and premises. This keeps disjunctions intact. The kernel checks the
closed proof before instantiation and checks the application to the named
evidence in the resulting proof. Neither query receives the enclosing goal.
Failure of both attempts leaves the claim unproven (`unit_contradiction_test`,
`e2e_contradiction`, `negative_contradictions`).

It also rounds a row whose unknowns' coefficients share a factor its constant
does not (`integer_rounding.cpp`), and proposes each rounding as an
`IntegerSplit`, a case split of the integers whose two cases the kernel checks:
a wrong bound leaves a case the kernel does not see refuted, and the claim
stays unproven (`unit_refutation_test`, `e2e_integer_divisibility`).

The nonlinear automation (`compiler/automation/src/nonlinear.cpp`,
`nonlinear_lemmas.cpp`) is another, and adds nothing to any TCB. It builds
lemmas about products of bounded unknowns -- monotonicity of a product over a
bounded range, by the kernel's unsigned induction, and the bounds, McCormick
inequalities, squares and orderings derived from it -- and the kernel checks
each lemma when it is built and again inside every proof that uses it. Each
premise of a use, and each range it guesses for a factor, is a linear step the
kernel checks. A signed product's representability is shown by rewriting its
operands, through equalities the kernel checks, into conversions from narrower
types, so the kernel's own representability rule for products of converted
values (`KERNEL.md` 12) decides it. No rule, axiom or trusted lemma is added,
and a lemma the kernel refuses is never used.

The quotient search (`compiler/automation/src/quotients.cpp`) and the table
case analysis (`compiler/automation/src/tables.cpp`) are others, and add
nothing to any TCB (RFC 0033). The first instantiates rows of the integer lemma
table at the quotients by unknown divisors a goal and its facts mention, each
premise established by a linear step the kernel checks; the second takes cases
on `x <= c` for each value `c` a table of implications in scope, `(x == c) ==>
P`, is premised on, and uses an implication only where a linear step proves
its premise. Before its cases it supposes each side of every conjunction in
scope on its own, by the kernel's implication introduction and elimination
from conjunction elimination, so arithmetic may cite a fact by that hypothesis;
this changes how evidence is shaped, not what a proof may conclude. Every case
is the kernel's conditional elimination, and a search that finds nothing, or
runs out of budget, leaves the claim unproven.

The bitwise bounds search (`compiler/automation/src/bit_bounds.cpp`) is
another, and adds nothing to any TCB either. For each unsigned type it builds
one lemma relating `a & b`, `a | b` and `a ^ b`, as the core states them, to
`a` and `b`, from lemmas over a few unknowns -- the McCormick inequalities of
two bits, the halving of a value, the merge of two blocks of bit positions --
each checked by the kernel, and the kernel checks the whole lemma when it is
built and again inside every proof that uses it. Each thread retains up
to four closed lemmas, keyed by type and the number of bits that may be
set. A fresh search in an empty context builds each one independently of
the caller. The two sides of a conjunction can use a common lemma through
implication elimination. Each side still needs its own derivation, and
the kernel checks the resulting conjunction. The case
analysis on a shift's count (`compiler/automation/src/selections.cpp`) builds
nothing the existing conditional elimination does not, and closes a case only
by a refutation the kernel checks.

The counterexample search (`compiler/automation/src/counterexample.cpp`) is a
counterexample generator in the sense of this section, and it is outside every
TCB because nothing it returns is used as evidence. It runs only for an
obligation whose verdict is already decided and is not `PROVEN`. It
gives the goal's variables, and the members and elements it reads of them,
candidate values and evaluates the goal at those with the kernel's own
normalization, and it reports an assignment only where every premise evaluates
to true and the conclusion to false. The assignment appears in a diagnostic
note, in `cppl explain`, in editor hover and as typed values in CLI and
editor JSON. The structured model also records when sets and maps must
hold no other keys. No verdict, trust report, interface or proof evidence reads it,
so a wrong counterexample can mislead a reader but cannot make a claim
`PROVEN`, `TRUSTED` or refused. A search that finds nothing says nothing about
the goal (`SPEC.md` CEX-001, CEX-002). `cppl check`, `cppl prove` and
`cppl explain` run the same pipeline as a compile and print what its verdicts
already are, so they add nothing to any TCB either. `cppl trust-report` prints
the report of the same compile, and only after every file verified and Clang
accepted it.

The lines `assuming:` and `to prove:` state a goal in the words of the source
(`compiler/obligations/src/readable.cpp`). They are for reading only. They are
written from the kernel's proposition after the verdict is decided, nothing
reads them back, and they are no part of an obligation's identity. The line
`goal:`, which `cppl explain` writes `kernel goal:`, is what the kernel checks; if the
two ever disagree, it is right.

The states of a written proof that `cppl explain` and the editor's hover show
(`compiler/obligations/src/generate_states.cpp`) are for reading only too. They
record what each statement was given and left while its evidence was built, and
nothing reads them back. Whether a proof is called accepted is copied from the
kernel's verdict on its obligation (`compiler/driver/src/pipeline.cpp`), and a
statement is said to close its goal only then. `cppl prove` groups obligations
under their claims and calls a contract PROVEN only where the trust closure
lists it as proven (`compiler/driver/src/claims.cpp`).

The proof search itself stops at such values (`compiler/automation/src/refuter.cpp`).
Where the kernel's normalization makes every premise of a goal true and the goal
false at some values of its integers, the goal has no proof, so no strategy is
tried for it. The values are 0 and 1 for a few integers, and those of integer
solutions the arithmetic search finds. They are no evidence: a wrong one would
leave a claim unproven and could not make one `PROVEN`.

The proof-search cache (32.4) is another. It proposes the proof an earlier
search found for the same question, the kernel checks it for the goal now asked
before automation uses it, and a proof it refuses leaves automation to search as
though nothing had been proposed.

## 6.1 SMT and SAT solvers

Preferred architecture:

```text
obligation
    ↓
solver
    ↓
certificate / proof evidence
    ↓
independent checker
    ↓
accepted evidence
```

**[TCB-SOLVER-001]** Solver search heuristics are not trusted when the solver produces independently checkable evidence whose complete semantic content is checked.

**[TCB-SOLVER-002]** If a solver result is accepted without independently checkable evidence, the solver, its relevant configuration, and any translation into its input language are part of the TCB for that result.

**[TCB-SOLVER-003]** A solver timeout, `unknown`, crash, unsupported result, malformed certificate, or incomplete certificate MUST NOT be promoted to proof or trust automatically.

The built-in `smt-integer` search is an untrusted producer under
TCB-SOLVER-001. The kernel checks each premise, the two cases of a
Boolean decision, and the arithmetic certificate for each theory step.
It reconstructs the constraints using the terms' original types.
Exhausting the search leaves the obligation without a candidate from
this strategy. Cache reuse requires the same check (TCB-CACHE-006).
There is no new assumption, trusted solver or kernel rule.

## 6.2 AI systems

**[TCB-AI-001]** AI systems are never formal authorities by virtue of being AI systems.

**[TCB-AI-002]** AI-generated source, specifications, Laws, proofs, trusted declarations, patches and refactorings MUST be treated exactly like human-authored candidate input.

**[TCB-AI-003]** An AI explanation, confidence value, chain of reasoning, majority vote, or self-review MUST NOT substitute for formal evidence or explicit trust.

**[TCB-AI-004]** An AI system MAY modify trusted declarations only as ordinary source editing; the resulting trust expansion MUST remain explicit in source and reports.

---

# 7. Source-to-core correspondence TCB

The proof kernel proves propositions. It does not, by itself, establish that those propositions correspond to the user's C++L source.

The source-to-core correspondence boundary therefore includes every mechanism that can change:

```text
which source construct is being verified
which C++ entity a name denotes
which runtime value a formal term denotes
which path or state is represented
which precondition/postcondition is associated with which function
which write affects which storage
which effect summary applies to which call
which proposition is submitted for which source obligation
```

**[TCB-CORR-001]** A frontend/elaborator is outside the end-to-end TCB only to the extent that an independent checker validates its source-to-core mapping.

**[TCB-CORR-002]** Kernel validation of a proof term does not validate a frontend's choice of proposition unless the kernel receives and validates enough certified source-semantic information to reconstruct that proposition independently.

**[TCB-CORR-003]** Source locations, generated helper names, textual spellings, presumed line directives, or unstable addresses MUST NOT be used as semantic identity when Clang/C++ semantic identity is required.

**[TCB-CORR-004]** Ambiguous correspondence MUST fail closed.

---

# 8. Preprocessing, recognition and source ownership

C++ preprocessing occurs according to the selected C++ mode before C++L contextual interpretation as specified by `SPEC.md`.

The recognition layer decides which token sequences are ordinary C++ and which are C++L constructs. That decision is trust-sensitive.

**[TCB-SOURCE-001]** The recognizer MUST preserve ordinary C++ token meaning outside valid C++L grammatical contexts.

**[TCB-SOURCE-002]** A recognition defect that can reinterpret ordinary C++ as proof-only syntax, erase runtime-bearing text, attach a contract to the wrong declaration, or change a C++ expression into a different formal proposition is a correspondence-TCB defect.

**[TCB-SOURCE-003]** Macro expansion, conditional compilation, included source, module imports and generated source participating in verification MUST be bound to the exact analyzed token stream.

**[TCB-SOURCE-004]** Verification results MUST NOT be reused for a semantically different preprocessed program merely because original filenames and source line numbers match.

## 8.1 Analysis text and runtime text

If an implementation creates a transformed analysis view and a distinct runtime view, the mapping between them is trust-critical.

**[TCB-SOURCE-005]** The toolchain MUST establish that ordinary runtime-bearing C++ semantics are preserved between the analyzed program and the runtime program.

**[TCB-SOURCE-006]** Proof-only source MAY be erased only where `SPEC.md` defines it as proof-only.

**[TCB-SOURCE-007]** Runtime-bearing lowering, such as refinement aliases, MUST be canonical and semantically constrained by `SPEC.md`; arbitrary source rewriting MUST NOT hide behind the term "erasure".

The analysis text may also carry a reference whose only purpose is to make the C++ authority expose an entity it otherwise reports no cursor for, such as the specialization an explicit instantiation names, with the template arguments written there. Which entity that reference denotes is resolved by the C++ authority, not by the text that names it. No proof rests on that reference being written: the instantiated body is found by the contract it names (`clang/src/instantiations.cpp`), and the reference only lets the written template arguments be checked as those of every other named specialization are.

**[TCB-SOURCE-008]** An analysis-only reference emitted to make an entity reachable MUST name it with the spelling the source used, and MUST NOT select among candidate entities itself. What it reaches is then whatever ordinary C++ name lookup and template argument resolution select, which is the same authority every other construct is resolved by (`TCB-CLANG-002`).

libclang reports no cursor for the init-statement of a `switch` or of a range-based `for`. The analysis text writes either as the block C++ defines it to mean, the init-statement followed by the statement without it ([stmt.switch], [stmt.ranged]; `project_head_initializers` in `compiler/frontend/src/projection_paths.cpp`), so every reader of a body meets the init-statement where it runs; the runtime text keeps the head as written. That equivalence, and the projector's reading of the `;` that ends the init-statement and of where the statement ends, are correspondence TCB. Where it does not find the end, the head stays as written and the statement is refused by name, in a verified body and in an unsafe block (`negative_head_initializers`).

A function-try-block of a function that is no constructor and no destructor is written there as a body whose one statement is that `try` statement, which is what C++ gives it ([except.pre], [except.handle]): its handlers see the parameters, whose lifetime ends after them, and the function returns where one ends (`try_verified`, `project_contracts`; `negative_exception_handlers`). That of a constructor or a destructor is refused by name, since its handlers run after the object's bases and members are destroyed and throw the exception again where they end (`negative_constructors`, `negative_destructors`).

The analysis text declares what the runtime text does not: the projection of each Law, proof and clause. Were ordinary C++ able to find one of those declarations, the analysed program would differ from the runtime one wherever lookup, overload resolution or a detection idiom met it, and a contract would be verified for a specialization the program never instantiates (`SPEC.md` `LAW-008`).

**[TCB-SOURCE-009]** No declaration the analysis text has and the runtime text lacks MAY be found by ordinary C++ name lookup, overload resolution or argument-dependent lookup. Each either carries a name reserved for the projector, which a unit is refused for spelling, or, for the projection of a Law or a proof whose name the author chose, is declared in a namespace with such a name that no using-directive outside another such projection nominates.

In this implementation every Law and proof is projected into a formal namespace nested in the namespace it is written in, named after that namespace's path, and only those projections nominate the formal namespaces of the namespaces enclosing them (`compiler/frontend/src/projection_scopes.cpp`, `formal_scopes`). A Law in an inline namespace's formal namespace would be visible beside ordinary declarations again; that mutation is caught (`law-formal-namespace-hidden`). Ghost declarations are the other analysis-only declarations with names the author chose, and are checked by the ghost scan (`TCB-ERASE-005`).

What the analysis text names can change the program as much as what it declares. A class template's specialization is instantiated once, at its first use, and keeps what it declared and computed there: a friend it defines is defined for the rest of the unit, and a detection idiom after it answers otherwise. A Law taking a `Set<0>` by value instantiated `Set<0>` in the analysed program alone, its friend made an enumerator 1 there and 0 in the program run, and a contract stating 1 was proven of a program that printed 0 (`SPEC.md` `ERASE-019`).

**[TCB-SOURCE-010]** Proof-only text MUST NOT make the analysed program instantiate a template where the runtime program does not. Each construct of it that could is refused, unless what it instantiates is the standard library's, at arguments that are themselves admitted, a class template of data alone, whose specialization neither declares anything outside itself nor depends on where it is instantiated, named nowhere its deduction guides would be deduced, or an alias template that only forms a type. A class of the program's own reached by such text is judged by what using a value of it may instantiate; a base or data member of it declared outside proof-only text, of an implicit specialization of a class template, was completed by the class's definition in the runtime program as well, and is judged only by what its template defines on demand, which must be nothing a use of the class reaches without naming it, and by the types it is instantiated at and holds its data members at (`SPEC.md` `ERASE-019`).

In this implementation the projector records every run of the analysis text the runtime text lacks, the generated text and each ghost declaration (`Projection::proof_only`), and the bridge walks Clang's resolution of those runs and of the specializations of verified templates and of their clauses (`clang/src/proof_instantiation*.cpp`). It refuses a run that names or calls a template the program declares, reads a member of its specialization, has a value whose type involves one, names a variable template, or calls a function or applies an operator to a class or enumeration where a template of the program's has that name, since overload resolution deduces every candidate of the name whichever it selects. A class of the program's own is admitted only when it declares and befriends no template and nothing it may call implicitly, its bases, members, constructors, conversions, destructor and assignment, involves one. A clause restating its function's parameters is held to the rule for each parameter its function's declaration did not complete: one taken by value, of a function the unit only declares. What the walk trusts is stated here rather than checked:

- that libclang reports every declaration, reference and type the walked runs resolve, including the specializations of verified templates the bridge collects. A specialization of a verified template reached only through another template is not collected, and neither its contract nor its clause is checked (`TCB-TEMPLATE-001`);
- that the standard library's templates, declared in a system header in `std` or a namespace the implementation reserves, mean the same wherever they are instantiated at what the rule admits. The rule does not check what a standard template instantiated at one of the program's types finds by argument-dependent lookup from inside its own instantiation, which may be a template of the program's. That no declaration between a proof-only use of it and the program's own use changes what it finds, or whether a concept it checks is satisfied, is checked for the functions the paragraph after this list names and trusted for everything else: the program verified would otherwise keep the answer the first use cached. A third party's header is held to the rule the program is, a system header too. Which declarations are the implementation's own is read from the names C++ keeps for it (`implementation_entity` in `clang/src/implementation_entities.cpp`), never from the header alone: what stands in `std` or in a namespace with a reserved name, or outside every namespace under a reserved name. An instantiation is judged by what it is instantiated from and a friend by the class that defines it; a specialization written out in `std` is the library's only where each declaration its arguments name is, and each template parameter of a partial one has a reserved name (C++ [namespace.std], [lex.name]). Trusted is that a third party's system header adds nothing else to `std` and takes no reserved name; that it specializes no variable template of the library's partially is trusted as well, since libclang shows no such specialization as one.

For type references exposed by libclang the walk checks the physical position of a program type's definition at each proof-only use, including through reference aliases. A definition later in the same unit prevents verification. A direct concept argument involving a program class or enumeration is also refused, since later overloads can affect lookup even for a complete type. 

A template of the library's other than a modeled class, named in proof-only text beside a class or an enumeration of the program, directly, through an alias, through the type of an expression, or held by a specialization of a template of the program's, and a function or member of the library's whose type or class involves one, is refused where the unit first declares after that text a function argument-dependent lookup may find for the library: an overloaded operator, a function with a name C++ assigns to that lookup (`library_lookup_name` in `clang/src/proof_instantiation_cursors.cpp`: [swappable.requirements], [range.access], [iterator.cust], [cmp.alg], [syserr], [time.parse], [mdspan.sub], [valarray.transcend], [linalg.reqs.val], [tuple.like]), a function with a reserved name, or a using-declaration of such a name. The analysed text is one preprocessed buffer, so a function a header declares stands where the header is included; one declared before the text and again after it stands where it was first declared, and a declaration with no place in that buffer, such as one a module exports, counts as declared after all of it. Trusted is that the library calls no other name without qualification; that the definitions of the class templates this implementation models (`std::vector`, `std::basic_string`, `std::basic_string_view`, `std::span`, `std::array`, `std::optional`, `std::expected`, `std::variant`, `std::pair`, `std::tuple`), with their bases, look nothing up for their arguments where they are instantiated; and that a data member of an object of one, or a member function of it that is no template and has a written result and no computed exception specification, was declared in full with its class. Regressions: `proof_instantiation_library_*` in `negative_proof_instantiation`; mutation entries `proof-instantiation-library-*`.

The rule is conservative: a use of a specialization the program has instantiated before it is refused as well, since the walk cannot tell where the program first instantiates anything. Mutations removing the check, treating every class or alias template as inert, ignoring a class template's deduction guides, ignoring overload candidates of a call or an operator, ignoring standard templates' arguments, skipping the clauses of verified templates' specializations, exempting restated parameters, taking a declared function's clause for a defined one's, admitting a variable template, ignoring a function the library may look up that the unit declares later, itself or by a using-declaration, taking a later redeclaration for the first, holding a modeled class or its plain members to the check, or leaving ghost declarations out of the proof-only text are each caught (`scripts/test-mutations.sh`, `proof-instantiation-*`).

---

# 9. Clang and C++ semantic authority

C++L delegates ordinary C++ parsing, name lookup, overload resolution, type identity, template substitution, access control, object-model semantics and other supported C++ semantic questions to the selected C++ semantic authority.

For implementations using Clang, this makes Clang part of the correspondence and runtime trust chains for claims that depend on those answers.

**[TCB-CLANG-001]** C++L MUST NOT independently guess a C++ semantic fact when the selected C++ authority resolves it differently.

The [ordinary C++ source modes](COMPATIBILITY.md#6-supported-c-source-modes)
use the driver's effective language for analysis and native compilation.
Formal names erased before Clang sees them follow that mode's keywords
(WORD-006). The same effective modes have the same interface identity,
including C++98 and C++03 on Clang 22. ISO and GNU modes remain distinct.
Source compatibility introduces no axiom or implicit contract. Section
28.4 records the C++26 library assumptions (STDOBL-044).

**[TCB-CLANG-002]** Formal lowering of a C++ expression MUST use the resolved operation, conversions, type, value category, declaration identity and template instantiation selected by C++, not merely its textual spelling.

**[TCB-CLANG-003]** Overloaded operators MUST NOT be lowered as built-in operators unless the selected C++ semantics establish that the built-in operation is the operation invoked.

**[TCB-CLANG-004]** A C++ conversion MUST NOT be ignored merely because source and destination have similar textual types.

**[TCB-CLANG-005]** If the implementation cannot obtain enough C++ semantic information to model a construct soundly, verification MUST fail closed for the stronger claim.

**[TCB-CLANG-006]** The C++ semantics a proof reads MUST be resolved for the target the runtime program is compiled for (`SPEC.md` ARITH-014). This implementation resolves them with libclang and compiles with the Clang driver, two programs that each decide a target, and the driver decides from more than its arguments: from the target prefix of its own name (`i686-linux-gnu-clang++`) and from the configuration files it reads, neither of which libclang sees. Before a unit with C++L is analysed, the driver is asked, with the unit's own arguments, for the target triple it selects (`-print-target-triple`), the triple its compile job runs with (`-print-effective-triple`) and the configuration files it reads (`--version`). libclang is given that target and exactly those files, each by the path the driver reports reading it at, reading no default configuration of its own and looking for no file the arguments name by `--config` again: libclang, which runs as a `clang` of its own, does not search the driver's directory, and would read another file of that name, or none. The triple libclang then reports having resolved the unit for (`clang_TargetInfo_getTriple`) MUST equal the driver's effective triple. When the driver cannot be asked, or the triples differ, the unit is refused, never verified for another machine (`compiler/driver/src/target.cpp`, `tests/negative/analysis_target.sh`). The comparison is of triples: two configurations of one triple that differ in an option the driver is given and libclang is not, such as one a wrapper script around the driver adds on its own, are not told apart. So the options themselves MUST be the same: libclang and the driver preprocessing the unit are given the unit's own arguments with its inputs, `-o`, `-c` and `-S` taken out, and the driver compiling its runtime program the same arguments with the unit replaced, and each of these is cut only between one option with all its values and the next. That compile leaves out the options only preprocessing reads, and the analysis is given what it leaves (`runtime_arguments`), so one that selects the target and is lost there refuses the unit by the comparison of triples (`COMPATIBILITY.md` COMPAT-ARGS-001, `tests/unit/driver_arguments_test.cpp`). Which arguments are an option's values is read from the option table of Clang 22 (`separate_values`, `compiler/driver/src/options.cpp`), the table of the libclang the analysis is made with, which refuses an option it does not know. A value is never taken for an input or an option of its own, as `--include-directory dir` or `-Xclang -c` once were, which left an option to take the next argument, such as `-funsigned-char`, as its value in one command and not in the other (`tests/negative/analysis_options.sh`, `tests/unit/driver_options_test.cpp`). The driver's own program also edits its arguments before it reads any, and libclang does not: it replaces each argument beginning with `@`, wherever it stands, an option's value too, with the arguments the response file it names holds, and it applies the edits `CCC_OVERRIDE_OPTIONS` names. One that stands behind an option (`-mllvm=@file`, `-I@file`) it hands on, and the compiler proper replaces it. A unit with C++L is therefore refused when any argument begins with `@`, one of its compile jobs among them (`-###`, asked where an argument holds `@` or a configuration file is read), and, by the CLI and the editor alike, while `CCC_OVERRIDE_OPTIONS` is set, even empty, whatever the file or the variable says; a unit without C++L is compiled as the driver compiles it (`compiler/driver/src/driver.cpp`, `compiler/driver/src/pipeline.cpp`). `CL` and `_CL_` edit the arguments too, in clang-cl mode alone, where the driver writes what it preprocesses to its standard output and not to the file it is asked to, so no unit is read in that mode and each is refused. Every other environment variable the driver reads is read by the driver library that libclang runs in this process under the same environment (`CLANG_NO_DEFAULT_CONFIG`, `COMPILER_PATH`, `SDKROOT`, the `*_DEPLOYMENT_TARGET` variables), changes only what the driver preprocesses, which the analysis and the program are both made from (`CPATH`, `CPLUS_INCLUDE_PATH`, `SOURCE_DATE_EPOCH`), or names only where the driver logs (`CC_PRINT_OPTIONS` and its kind). `CLANG_CONFIG_FILE_SYSTEM_DIR` and `CLANG_CONFIG_FILE_USER_DIR` are settings of the Clang build, not variables the driver reads. The driver named by `--cppl-clang` is trusted to be given the arguments the analysis is given, and nothing more, and to read which of them are values as that table does (TCB-RUNTIME-001).

For Apple targets, Clang 22 can return the same unexpanded triple from
both print queries. In that case the effective target for TCB-CLANG-006
comes from the single `-triple` of the driver's `-cc1` compile job
(`-###`). Analysis must match it exactly. Interfaces and JSON reports use
the job's deployment target, including the OS version and simulator
environment. With `-save-temps` or `-fembed-bitcode` the driver splits the
compile into several jobs, each of which reads what the one before it
wrote, and every one of them has to name that target. A missing or
ambiguous job fails closed, and so does a program compiled more than once,
for several architectures or for a device. This relies on the same Clang
driver and job listing as the Objective-C++ language mode, whose semantics
are read from every job in the same way.
An SDK that `-isysroot` names decides that target where no option does,
so the compile of the runtime program is given it for every Apple system
(`reads_sdk` in `compiler/driver/src/arguments.cpp`,
`tests/integration/sdk_options.sh`).

The driver also compares the first line of the configured Clang
`--version` answer with the loaded libclang release before analysis
and proof-cache lookup (ARCH-CLANG-004). A missing or different release
refuses verification. The target, mode and configuration checks still
apply. This check relies on the selected compiler reporting its own
release faithfully. It cannot authenticate a replacement executable.

**Packs, as implemented.** A specialization of a function template is paired with the contract probes C++ instantiated beside it by comparing their template arguments (`SPEC.md` TEMPLATE-001, G.9). libclang reports that an argument is a pack and nothing of its elements, so the bridge reads nothing of a pack: its position compares equal to the same position of any other list, and what tells two specializations apart is the last entry of each list, the function whose body names the probe (`named_by` in `clang/src/collect.cpp`). That entry is what Clang resolved, not what the source spells, and it can pair nothing wrongly: a probe is paired with the one specialization whose body names it, and a probe two bodies name is neither's, so its contract is refused as not resolved (TCB-CLANG-005). The projector names each pack expanded where the body names its probes, `&ensures_1<Values...>` (`template_parameter_names` in `compiler/frontend/src/projection_declarations.cpp`). Folds and expansions are verified as Clang instantiated them, with two readings of the bridge's own, each refused where it does not apply: an expression statement that is a `void` expression with no operands, spelled by the ellipsis alone, is the empty comma fold `void()`, which evaluates nothing (`is_empty_comma_fold` in `clang/src/statements.cpp`); and an `if` condition that starts after its head's opening parenthesis is read as the condition only when the head holds one fold expression and nothing else, which Clang instantiates without the fold's own parentheses (`within_fold`). The name `values...[1]` that diagnostics give an element of an expanded pack is display only. TCB delta: none in the kernel; the correspondence code named here. Pinned by `e2e_fold_expressions`, `negative_fold_expressions` and RFC 0022's rows CONSTRUCT-079 and CONSTRUCT-081 in `e2e_safety_subset`, with the mutation entries `pack-*` and `fold-*`.

**Operands, as implemented.** libclang gives the children of a construct as one list, in which the expressions its type, its qualifier or its template arguments hold stand beside its operands, and shows a construct it exposes no kind of as it shows a node Clang adds around an expression (`SPEC.md` EXPR-031). Which of them are operands is read from how C++ writes the construct (`operands_among` and `children_of` in `clang/src/cursors.cpp`), and that reading is trusted for five things: that a cast shows its operand last, a declaration its initializer last where it has one, and a constructor call its arguments last, as many as Clang counts; that a name shows no operand; that a member access begins where the object it names begins, if it names one; that a node Clang adds has exactly the extent of the expression within it, and a construct the text writes never has, a comparison C++20 rewrites apart (`implicit_operand`); and that an expression libclang exposes no kind of, spelled by a type's name and `()` alone and evaluated by Clang to zero, is `T()` (`value_initialization`). Every other construct of no exposed kind is refused by name (TCB-CLANG-005). `unit_written_operands_test` pins each of these for the linked libclang in C++17, C++20, C++23 and C++26, so a release that shows one of them otherwise fails there. TCB delta: none in the kernel; the correspondence code named here.

**Expectations, as implemented.** A call of `__builtin_expect(e, c)` is read as `e` where `c` is an integer constant expression (`SPEC.md` ARITH-019), which libclang does not say of an expression: it reports a value for an overflow, too. The bridge asks Clang in a second parse of the same text, with each `c` that is no literal in a template argument at its own place, and refuses the unit where Clang reports an error in one, or anywhere (`ask` in `clang/src/expectations.cpp`). Trusted for it is that Clang accepts that argument only where `c` is such an expression, and that `c` does in the call what it does as a constant where every construct of it, and of the definitions it calls, is one the bridge names (`evaluated_apart`), so that both do the same operations on the same values in one order. Refused for not being shown to are a function that asks where it is evaluated or has no definition in the unit, which no builtin has, a virtual call, a call through a pointer or a conversion, a default argument, an object of class type, an allocation, floating point, whose rounding C++ leaves open, and a write that is no statement of its own to a variable the function holds, since Clang evaluates operands from left to right and C++ leaves that open too. TCB delta: none in the kernel; the correspondence code named here. Pinned by `e2e_builtin_expect`, `negative_builtin_expect` and `unit_expectations_test`, with the mutation entries `builtin-expect-*`.

**Declaration names, as implemented.** Every proof, contract, call, override and interface record names a declaration, and the bridge takes Clang's USR for that name while one declaration of the unit carries it (`symbol_of` in `clang/src/symbols.cpp`; `SPEC.md` TEMPLATE-003, DECLCOVER-015, DECLCOVER-016). A USR is not a declaration: Clang leaves an `enable_if` attribute and a trailing requires-clause out of it, writes a type it has no form for as a blank, and names every closure type of one scope alike, and every local class of one name in one inline function. Which declaration a cursor is, is read from Clang's canonical declaration. The first one a parse meets under a USR is named by the USR, each further one by the USR and the symbol it is linked as, and one that is linked as none, a template or a class, by the USR and its place among them; no name is given twice. A specialization of a function template is paired with its contract probes by the name of the function whose body names them, last among its template arguments (`named_by` in `clang/src/collect.cpp`), since Clang prints the arguments of two such specializations alike. This is correspondence code, trusted for two things: that two cursors of one declaration have one canonical declaration and two declarations have two, on the thread that parses and on the thread libclang indexes on; and that Clang links two functions of one unit as two symbols. A name is the unit's own. Another unit that meets the declarations in another order names them otherwise, and then finds under its name no record or the record of another declaration, which is refused because that record is bound to another symbol than the call is linked to (BIND-003); such a unit is refused, never proven by the wrong record. The scan of the erased runtime text is another parse and takes nothing from the order it meets declarations in: a definition is the one a record means where it carries the record's USR and is linked as the record's symbol (`erased_symbol`; BIND-001). Two things still go by the USR alone. The identity of a class type does (`clang/src/types.cpp`, `clang/src/collection_types.cpp`), so two local classes of one name in one inline function are one type to the verifier. The parses of the memory-safety profile do (`clang/src/runtime_domain.cpp`, `clang/src/resource_*.cpp`); each program of `negative_declaration_names` and `e2e_declaration_names` is refused under the profile. TCB delta: none in the kernel; the correspondence code named here. Pinned by `e2e_declaration_names`, `negative_declaration_names` and `unit_declaration_names_test`, with the mutation entries `declaration-name-*`.

## 9.1 Compiler bugs

A bug in Clang or another selected C++ semantic authority can invalidate a C++L source-level or executable-level claim whose correctness depends on that semantic answer.

Such dependence MUST NOT be described as logical-kernel trust; it is correspondence/runtime trust.

---

# 10. VIR and elaboration correspondence

Verification IR is a semantic boundary between resolved C++ and formal obligation construction.

**[TCB-VIR-001]** Each VIR value, place, type, control-flow edge, call, effect, lifetime event and formal proposition MUST correspond to the resolved source construct it represents.

**[TCB-VIR-002]** Unsupported or partially representable source semantics MUST NOT be approximated by a stronger or simpler VIR node that changes proof meaning.

**[TCB-VIR-003]** Information discarded from VIR MUST be irrelevant to every proof obligation derived from that VIR; otherwise discarding it is a correspondence defect.

**[TCB-VIR-004]** Malformed VIR received from an untrusted producer MUST be rejected before it can create an accepted assurance claim.

**[TCB-VIR-005]** If VIR is serialized or imported, semantic identities and trust dependencies MUST survive serialization without collision or ambiguity.

The native generator checks module structure before collecting definitions
or obligations (`vir/src/structure.cpp`). The check rejects a malformed
continuation even on an unused path and a contract capability carrying a
trusted Law name. It can only refuse a module. It cannot grant permissions,
authorize a call, supply a premise or certify correspondence to Clang.
Those checks remain with the producer and the scoped consumer. This adds
a rejection pass to the correspondence code. Kernel rules, axioms and
accepted sources of assumptions are unchanged.

Whole-module archives retain the distinctions in TCB-VIR-002 through
TCB-VIR-005, including the origin of each capability, receiver maps,
refinement indices, unsafe regions, written steps and trusted Law references.
The archive reader checks framing, digest, decoding budgets, canonical
values and VIR structure. Anyone can recompute a digest. The decoded
flags, versions and names are untrusted data. `inspect-archive` reports
structural counts only. There is no archive-to-proof admission path.
Any future consumer must independently establish source correspondence,
scope, permissions, assumptions and kernel acceptance.

The [portable VIR profile](../tools/cppl-vir/README.md) adds its JSON
decoder, type and scope validation, linkage, inventory and result mapping
to the correspondence and reporting TCB for `cppl-vir` only. These establish
which proposition was submitted and which declaration a verdict describes
(TCB-VIR-004, TCB-VIR-005). A producer can submit an accurate theorem about
an inaccurate model. Source correspondence, including any C, C++ or
TypeScript adapter, is reported `UNVERIFIED`. Location and frontend labels
are supplied data. No result binds an executable or authorizes erasure.

The same boundary covers the sum signature, constructor state, binder
scope, lexical loop targets and assignment of carried versions. Portable
sum inputs select abstract states from the existing structural provider.
No native library layout, state transition or payload lifetime follows
from them. A payload is visible only under the matching discriminator.
The residual is the complement of all named states, including for repeated
variant payload types. Break paths carry their own facts into the exit.
Only a false condition edge contributes the negated guard. Continuing
paths owe preservation and any requested descent (LOOP-002, LOOP-006).
These translations add no kernel rule, runtime operation or trusted Law.

Package digests pin inputs without authenticating a producer. The reader
reconstructs provider and consumer questions, checks closed portable proofs
against them and checks imported function bodies again. No new kernel rule,
axiom, solver, resource permission or cache trust is introduced. Only an
explicit assumption declaration can supply a logical trusted premise, through
the existing trusted Law mechanism and its transitive closure. Packages
exclude assumptions. Declared foreign contracts are inventory only, never
call summaries. They cannot establish purity, termination, effect freedom,
memory safety or any fact about the implementation.

The standalone configuration uses the same kernel and trust closure.
Loop state names are local values. The decoder allocates their versions
and sequences every initializer and update through the ordinary definedness
checks. A missing measure leaves termination open. Resource replay requires
the bound logical evidence to pass and the resource checker to accept the
submitted certificate. A conditional result identifies its assumptions
(MEM-021, MEM-022). The evidence digest alone establishes no correspondence
between a certificate's program, a JSON function and an executable.

The resource linker compares the definition context, semantic configuration,
symbol, implementation and entire effects of each imported contract. An
import remains a named assumption after the comparison (MEM-022). The
portable question reader uses the kernel's formation check for a closed
proposition. The empty proof slot supplies no hypothesis. Every published
answer must carry a closed proof accepted for that exact question.

Source replay places the selected adapter in the correspondence TCB. For
C17 and C++20 it additionally relies on the configured native compiler,
its environment and the driver's symbol reader (TCB-BIND-002). It checks
the submitted object against a fresh compile and records the symbol and
object digest. This check grants no native interface, validated link or
authority to substitute an implementation. Correct lowering and code
generation remain assumptions. No object check covers runtime loading.

The optional single-object Linux shared link also relies on the native
linker and dynamic symbol reader. Reproducing the linked bytes leaves
runtime selection and absence of interposition as explicit assumptions
(BIND-007, BIND-008). A paired resource certificate retains its own
assumptions and does not establish execution correspondence with the
scalar model. Package signatures in the optional client authenticate
release bytes under the caller's key. They add no logical premise. The
session cache stores only search candidates subject to ordinary kernel
checking on each use.

---

# 11. Obligation construction

Obligation construction is part of the correspondence TCB whenever the kernel does not independently derive the same obligations from certified source semantics.

**[TCB-OBL-001]** Every language rule that requires proof MUST generate all corresponding obligations on all relevant paths.

**[TCB-OBL-002]** Missing an obligation is a soundness defect even when every generated obligation is kernel-checked correctly.

**[TCB-OBL-003]** Generating an extra obligation may cause incompleteness but does not by itself create unsoundness; implementations SHOULD prefer conservative refusal to omitted obligations.

**[TCB-OBL-004]** An obligation MUST be associated with the exact source entity, logical value version, trust context, and semantic dependencies from which it was derived.

**[TCB-OBL-005]** A successful proof of one obligation MUST NOT discharge another obligation merely because their diagnostics, source text, or pretty-printed propositions are equal.

**[TCB-OBL-006]** Obligation identity MUST include semantic dependencies sufficient to prevent stale or cross-entity reuse.

---

# 12. Control-flow correspondence

Verified path reasoning depends on correct modeling of the C++ control-flow graph and evaluation order.

**[TCB-CFG-001]** Every reachable normal path relevant to a verified postcondition MUST be represented or conservatively rejected.

**[TCB-CFG-002]** Conditions supplied to a path MUST correspond to conditions actually established on that path under C++ evaluation semantics.

**[TCB-CFG-003]** Short-circuit evaluation, sequencing, temporary lifetime, branch polarity, fallthrough, early return, `break`, `continue`, and exceptional edges MUST NOT be approximated in a way that grants facts on paths where C++ does not establish them.

**[TCB-CFG-004]** A call in a condition MUST satisfy its own preconditions before facts derived from its result are made available.

**[TCB-CFG-005]** Facts from one mutually exclusive path MUST NOT leak into another path unless a valid join rule establishes them.

A claim that a path cannot occur (`SPEC.md` `VERIFIED-045`) ends its path in the control-flow model, so nothing after it on that path owes an obligation. The kernel checks the claim's evidence, but only against the facts the model says hold where the claim stands, and so which facts those are, and where the path ends, is correspondence TCB like every other edge. The claim adds no rule and no assumption; its evidence is built by the same refutation an omitted case uses (§19).

**[TCB-CFG-006]** A claim that a path cannot occur MUST be checked against exactly the facts established on the path to the point where it is written, read at the versions current there, and MUST end only that path.

## 12.1 Loops

When loop correctness is established through generated verification conditions rather than a kernel-native loop theorem, the loop-rule implementation is correspondence TCB.

**[TCB-LOOP-001]** The implementation MUST generate entry, preservation and exit obligations required by `SPEC.md`.

**[TCB-LOOP-002]** Every mutation capable of affecting an invariant or post-loop fact MUST be reflected in the loop's carried state or conservative havoc set.

**[TCB-LOOP-003]** `continue`, `break`, return, exceptions and loop-step semantics MUST be accounted for according to the loop form.

**[TCB-LOOP-004]** A partial-correctness loop MUST NOT be used to establish a total-correctness theorem about a value that requires termination.

**[TCB-LOOP-005]** A `decreases` proof MUST be checked on every continuing recursive/iterative path required by `SPEC.md`.

In this implementation the loop and recursion rules are correspondence TCB (`compiler/obligations/src/contracts_conditions.cpp`, `compiler/obligations/src/contracts_termination.cpp`, `compiler/automation/src/composition.cpp`). Every path that continues a loop owes its measure strictly smaller, lexicographically for a list, in the unsigned machine order or on mathematical integers with nonnegative membership proven at both readings, as an obligation the kernel decides; a `do` loop owes its invariant before the body first runs and decides at each iteration's end; a `for` without a condition is left only by `break` or `return`. Functions that call each other form a recursion group, found as a strongly connected component of the verified call graph. Each member states a measure of one length over its parameters, every call within the group owes the callee's measure at the call's arguments strictly below the caller's at its entry values, and each member's conditions suppose the others' contracts as the induction hypothesis. That supposition is the one exception to TCB-CALL-002, and it is sound only by well-founded induction on the shared measure: the group is established, and usable as proven call evidence outside it, only once every member's conditions and descents are proven, and a recursive function without a measure is refused. The order the descents state is proven well founded in `formal/rocq/Derived.v`: the obligation `lexicographically_below` builds means the lexicographic order of the measures' values (`holds_plex`), a supported unsigned value is nonnegative (`unsigned_nonneg`), and that order admits no infinite descent (`descent_wf`, `no_infinite_descent`); a proven descent is a step of that order (`descent_of_obligation`), and over any relation of calls each of which descends, a contract that holds of an invocation whenever it holds of every call the invocation makes holds of every invocation, with no chain of calls going on forever (`calls_wf`, `group_induction`, `group_terminates`). Which calls a member's body makes, what its contract means of an invocation, and that the conditions proven are that induction's step need an execution semantics of VIR the model does not have, so that every continuing path and every call in a group owes a descent, and that the group's establishment instantiates this induction, rest on reading. A contract is reported total only when every loop and callee it depends on terminates (TCB-LOOP-004); a function stating `decreases` that is not is refused. No kernel rule is added: a recursive function is never admitted as a definition.

**Range-based `for`, as implemented.** A range-based `for` over a range `SPEC.md` STDMODEL-019 models is lowered by the one loop lowering (`lower_range_for`, `lower_range_iteration`, `advance_range` in `clang/src/range_for.cpp`), with a position the program does not have: 0 before the loop, carried, compared with the range's length at every head, one more at the end of every iteration that goes on, so `continue` reaches the step and `break` and `return` do not (TCB-LOOP-003). Each iteration forms the element at the position through the same element formation a subscript uses (`sequence_element_at`, `symbolic_element_at`), so it owes `position < length` and, over a span parameter, its capability, and a loop variable by reference is bound to that place as a reference local is. What this trusts, as correspondence: that C++'s iteration over these ranges -- from `begin()` to `end()`, both taken once, through the iterator or pointer each type has -- visits exactly the elements at positions 0 to the length taken before the first iteration, in order, each once, which holds for a vector, a string, a span and an array while their storage is not replaced; that libclang's children of the statement are its loop variable, its range and its body, and that an initialization statement, which libclang does not expose, stands in the analysis text as a statement before the loop (8.1), one left in the head being found in the statement's tokens and refused; and that a range named directly is evaluated without effect. The storage the iteration stands on is the sequence root an element is formed at, and an iteration whose path established another version of it -- another storage generation (STDMODEL-015) -- before going on is refused, naming what established it; the path walk does not rely on the loop's carried set for that, since a write the scan missed would still change the version. A loop variable bound to an element by mutable reference makes every entry that may be such an element carried (TCB-LOOP-002). Written without `decreases`, the loop states `length - position` as its measure, an ordinary loop measure the kernel checks on every continuing path (TCB-LOOP-005); nothing about termination is assumed. TCB delta: none in the kernel, no axiom and no assumption; the correspondence code named here. Pinned by `e2e_range_for`, `negative_range_for`, `range_for` in `e2e_erasure_equivalence` and CONSTRUCT-094 in `e2e_safety_subset`, with a mutation entry for each check.

**`goto`, as implemented.** A `goto` is lowered as correspondence code (`lower_goto` in `clang/src/jumps.cpp`; `SPEC.md` C.11, COVERAGE-040, EDGECASE-089): it continues at its label, under the versions current where it stands, leaving every loop and switch between the two as a `break` leaves them, and what follows the label is lowered again on that route. So a fact used after a label is one the route that reached it establishes, and no fact is carried from another predecessor: the join keeps only what every path into the label proves. Only a label later in a statement list that encloses the `goto` is reached. A label before it would close a loop with no invariant, one inside another statement is a way into its middle, and a jump past a declaration into its scope leaves a local standing whose declaration never ran; each is refused, as is a computed `goto`. An error here -- a label found in the wrong list, a loop or switch frame not left, a skipped declaration missed -- would let a path run statements C++ does not run, or skip ones it does, and prove a contract about a program other than the one compiled. Regressions: `e2e_goto_statements`, `negative_goto_statements`, `e2e_safety_subset` (CONSTRUCT-099); mutation entries `goto-forward-only`, `goto-leaves-loops` and `goto-skipped-declaration`.

---

# 13. Function contracts and calls

Function-contract composition is trust-sensitive because callers reason from summaries rather than re-proving callees at every call.

**[TCB-CALL-001]** A contract MUST be bound to the exact C++ callable entity to which it belongs.

**[TCB-CALL-009]** Function invariants (CONTRACT-016) extend the trusted
source-to-contract correspondence. The entry and exit predicates come from
the same resolved expression. The exit copy reserves the result slot so a
quantifier cannot capture it. Each copy follows its explicit predicate in
the conjunction, including for guarded definedness. Both must survive
declaration matching and interface hashing. Replay formats that can describe
only the explicit exit probe omit the unsupported replay row. The verification
condition producer folds assignments, fresh values and assumptions backwards
over each path prefix. A missing path or misplaced binder could change what
is submitted to the kernel. Coverage checks and kernel acceptance remain
required. Regressions include `function-invariant-entry`,
`function-invariant-exit` and `wp-result-substitution`.

**[TCB-CALL-002]** A verified definition MUST discharge its own contract before that contract may be used as proven call evidence, unless an explicit trusted Law supplies the relevant proposition.

**[TCB-CALL-003]** A caller MUST prove every applicable callee precondition at the call site.

**[TCB-CALL-004]** A callee postcondition may be assumed only for normal-return paths to which that postcondition applies.

**[TCB-CALL-005]** Call argument substitution MUST preserve C++ parameter binding, conversions, aliases, reference collapsing, object identity and value categories relevant to proof.

**[TCB-CALL-006]** Recursion, mutual recursion and call cycles MUST NOT create proof by circular use of an unestablished contract.

**[TCB-CALL-007]** A call through virtual dispatch, function pointer, callback, generic callable or other dynamic target set MUST use only guarantees common to every target permitted by the verified dispatch model, unless the dynamic target is itself proven.

The Clang bridge extends the correspondence TCB for calls through an
immutable local function pointer. `fixed_function_target` checks the canonical
prototype and the internal-linkage function named by the initializer, either
by decay or built-in address-of. `resolved_callee` requires a direct read of
that declaration. Only integer arguments and results are admitted, so the
call conveys no storage alias. The ordinary call and exception paths use the
resolved declaration. No kernel rule, axiom or assumption is added.

The bridge also extends the correspondence TCB for two immediate reads
(EXPR-024, MEM-007). `integer_reference_source` checks Clang's canonical
integer types and excludes volatile access before reading a named object
through a const reference cast. `active_union_initializer` requires a
temporary POD union initialized by one positional scalar and checks that
the field read is its first field. Only that initializer supplies a value.
Neither path establishes a writable alias, a capability or an extra premise.

For a direct assignment to a scalar member of a POD union, the bridge
records a single active field after evaluating the right operand
(`STORAGE-006`, `CONSTRUCT-121`). The object must be the sole reference
parameter, a mutable lvalue reference. The other parameters are scalar
integer values. A scan of the entire body requires straight-line direct
assignments and scalar expressions, excluding calls and escaping aliases.
Every field must be an unqualified integer or boolean with sufficient
alignment. Bit-fields and attributes prevent admission. Each assignment
replaces the preceding field identity and value. A read requires the exact
current field of that object. The bridge assumes no active member on entry
and exports no product representation of the union.

For CONSTRUCT-104 the correspondence TCB checks both an empty literal and
Clang's assembly template, one integer register input, no output, no
clobber and no jump. The input is evaluated on the statement's path and
bound as a discarded value. It still owes defined behavior. The volatile
statement survives erasure and excludes purity. No instruction semantics
or guarantees about memory ordering are inferred.

**Default arguments, as implemented.** A call relying on a default argument is lowered with the default evaluated where the call stands, as the argument written there (`SPEC.md` R.16, TCB-CALL-003, TCB-CALL-005), so the callee's precondition, its refined parameters and its measure meet the default's value through the same obligations as any argument's, and a call the default makes is a call of the caller's path. The lowering is correspondence TCB in the Clang bridge (`clang/src/default_arguments.cpp`: `is_default_argument`, `default_argument_of`, `lower_default_argument`). It trusts that libclang presents the argument Clang supplies from a default, and only that, as an unexposed expression with no children and no extent; that a call's arguments stand at its callee's parameter positions, as for every argument the bridge lowers; and that the initializer of the parameter of the declaration the call names is the expression Clang evaluates for it, an earlier declaration's default inherited and a template's instantiated before the call uses it. Clang evaluates something else only where it rewrites a default at each call, for a source-location builtin or an immediate invocation, whose value only a source-location builtin can make differ between calls; the bridge models no source-location builtin, so a default reaching one is refused rather than evaluated at the declaration. A default is lowered with none of the caller's parameters, locals or object in scope, which C++ forbids it to use: anything of the caller's state it would read is refused, never read. A reference parameter's default, a default the bridge cannot lower, and one calling a function that is not pure are refused naming the parameter and the function whose default it is. The ghost scan descends into a default a ghost initializer relies on, so its effects and its calls are the initializer's (erasure TCB, §29). The default is no part of the contract: the projector writes the declarations a contract is read back from with the function's parameters and without their defaults (`without_default_arguments` in `compiler/frontend/src/projection_declarations.cpp`), refusing a default whose end only lookup could tell, and elaboration reads a clause only from a declaration whose parameters agree with the function's in number and type, `result` after them for a postcondition (`elaborate_contract` in `compiler/elaboration/src/elaborate_contracts.cpp`), so an error in that text cannot bind a parameter of the clause to another or `result` to a parameter. A contract's identity in a verification interface depends on no default (31.1): a caller in another unit relies on its own declaration's default, verified in that unit. TCB delta: none in the kernel, no axiom and no assumption; the correspondence code named here. Pinned by `negative_default_arguments`, `e2e_default_arguments`, `unit_default_arguments_test` and `default_arguments` in `e2e_erasure_equivalence`, with a mutation entry for each check.

**Entry values, as implemented.** `old(e)` in a postcondition is `e` read in the function's entry state (`SPEC.md` 11.4, VERIFIED-031, JUDGMENT-006; TCB-CALL-004, TCB-CALL-005). No kernel rule, axiom or assumption is added: an entry value is one more copy of the parameters, bound outermost, and the kernel checks every goal over it. The correspondence code is trusted for four things. The projector writes each form a postcondition writes, `old` followed by a parenthesis and not after `::` or `.`, as `$ol`, the same number of bytes, and declares `$ol` once before the first token as a function template with no definition (`compiler/frontend/src/entry_values.cpp`); the probe is refused unless it writes exactly as many forms as the clause, and a unit spelling `$ol` is refused (`compiler/frontend/src/domains.cpp`). The bridge reads a call of that template, a function of the translation unit's own scope, back as the entry value of its operand, in a postcondition only, and refuses an operand reading a variable of static storage or a nested `old`; storage a pointer designates is refused before it, since a postcondition holds no capability to read it, and the bridge refuses a dereference, an arrow or a subscript through a pointer as well (`clang/src/entry_values.cpp`). The instantiation walk admits that template's specializations: it has no definition, so instantiating one instantiates its signature and reaches no code (TCB-SOURCE-010, `clang/src/proof_instantiation.cpp`). Obligation construction states a postcondition reading an entry value, of a function that may write a parameter, over the parameters' entry values, then their post-state values and `result`, and refuses `result` or a nested `old` inside the form (`compiler/obligations/src/entry_values.cpp`); where the function may write no parameter, every entry value is the value the call leaves and `old(e)` is `e`. A return path instantiates the entry values at the function's own parameters, a call at the values its arguments held before it (`suppose_call`), and an override check both functions at the same entry values (`contracts_overrides.cpp`). An entry value's operations owe definedness in the entry state. The postcondition proposition of a contract reading no entry value is the one it always was, and only a contract reading one adds a field to its interface statement (31.1). In a constructor no member holds an entry value, so `old(member)` is refused (CONTRACT-011), while a destructor's postcondition reads a member only under `old(...)`, since its lifetime has ended where the destructor returns (CONTRACT-012, TCB-OBJ-012); a local nothing assigned is handed by reference only to a parameter its callee assigns for its caller before any other use (TCB-EFFECT-007), where `old(...)` of the parameter is the value handed, which nothing constrains, so a precondition on it is not shown and no claim of the caller rests on it. TCB delta: none in the kernel; the correspondence code named here. Pinned by `e2e_entry_values` (a reference parameter, an object's members through a reference and through the implicit object, a by-value parameter, an array, a quantifier, `@Z`, a recursive call, a call in a loop, an override and a dispatched call, and a caller in another unit), `negative_entry_values`, the refused twin in `negative_refused_twins` and `conformance_contextual_identifiers`, with a mutation entry for each check a test reaches (`entry-values-*`).

**[TCB-OPERATOR-001]** A subscript `o[i]`, a call `o(x)` and a conversion of `o`, implicit or for a cast or a condition, that Clang resolves to a member function of the program's own class are that member function called on `o`, and MUST be verified as the call `o.operator[](i)`, `o.operator()(x)` or `o.operator T()` is (`SPEC.md` CONSTRUCT-056, CONSTRUCT-061, CONSTRUCT-063; TCB-CALL-001, TCB-CALL-005): the callee's contract composed at the call, the object's members the arguments of its implicit object, and what the callee may write of the object left at the post-state its contract states.

**Operator and conversion function calls, as implemented.** No kernel rule, axiom or assumption is added: such a call is lowered by the one member-call path (`call_object` and `receiver_argument` in `clang/src/call_objects.cpp`, the call in `clang/src/expressions.cpp`, its effects in `clang/src/calls.cpp`). The correspondence code is trusted for three things. That libclang presents an operator call as a call whose first argument is its object and whose other arguments stand at the operator's parameter positions, and a call naming its function as one whose first child is the member access naming it; `operator_form` tells the two apart and `call_argument` gives the argument of a parameter, and every reader of a call's arguments goes through them -- the lowering, the default arguments, the write scan (`clang/src/write_scan.cpp`), the container alias scan (`clang/src/aliasing.cpp`) and the ghost scan -- and the scan of what an unsafe block may change matches an operator's arguments past its object the same way and counts its object changed (`called_as_operator` in `may_rebind`, TCB-UNSAFE-002), a static operator's arguments past its object alike, so no argument is read at another parameter's position and no object goes unwritten. That a conversion function is a member function with an implicit object wherever one is asked for (`has_implicit_object` in `clang/src/signature.cpp`), so a conversion that writes its object has the effects a named call has, and the collector selects a verified one by its declaration's offset as any member (`clang/src/collect.cpp`). And that the projector reads `verified` before a conversion function's `operator` as the modifier and the type it converts to as the type of `result` (`SPEC.md` WORD-015; `begins_return_type` in `compiler/frontend/src/recognizer_declarators.cpp`, `try_verified` in `compiler/frontend/src/recognizer_state.hpp`). A static subscript or call operator (C++23) written on an object is presented the same way, its object first, though it has no implicit object: `static_operator_form` tells that call apart from one naming the function, `call_argument` reads its arguments one later as well, and the object is dropped only where evaluating it does nothing (TCB-OBJ-014); a variadic one, whose arguments are not counted against its parameters, is refused. Which overload and which conversion C++ selects is Clang's (§9). Refused by name: an operator outside the subscript, call, increment, decrement and binary forms described here, an operator of a class the library declares, a lambda's call operator other than where the lambda lowering follows it (`SPEC.md` CONSTRUCT-078), `std::function` (STDOBL-027), a member function returning a reference, a conversion to a type other than an integer, `bool` or an enumeration, a virtual conversion function, and an object that is not storage the caller names. TCB delta: none in the kernel; the correspondence code named here. Pinned by `e2e_operator_calls` (checked in each supported standard, with the erased program compiled by Clang alone), `negative_operator_calls`, the subset rows CONSTRUCT-056, CONSTRUCT-061 and CONSTRUCT-063 with their refused twins, and the mutation entries `operator-call-*` (`operator-call-static-*` for static operators) and `operator-conversion-function-verified`.

For prefix and postfix member `++` and `--` on a named object, the bridge
uses the chosen member and its ordinary receiver effects (EXPR-022,
CONSTRUCT-058). The postfix form must pass the integer literal zero
provided by Clang. That argument participates in precondition checking.
An explicit call by name passes its written argument. A returned value
is observed separately from the receiver's post-state. The usual reference
result restrictions apply.

For an immediate chain on an automatic struct object, `receiver_steps`
uses the local verified definition to establish the returned reference
identity (CONTRACTCOMP-012). Each nonvirtual method ends in the built-in
`return *this` after zero or more direct integer field updates. The call
arguments must be integer literals. The verifier checks the body, each
precondition and each update in call order. A final field projection reads
the live initialized slot of the same object. The reference cannot escape
through this rule. An imported contract, equal field contents or another
return path cannot establish this identity.

For binary `+`, `-`, `*`, `/`, `%` and the six equality and ordering
operators, `binary_record_call` admits a non-variadic const member taking a
const lvalue reference to the same class. Both operands must be named
non-volatile objects of that class. Clang determines the operation,
including rewriting and operand order (`SPEC.md` EXPR-022). A direct
field selection on a returned record evaluates the call once and reads
the field from its result. Both obligation generation and coverage
visit the call under the projection. A const receiver keeps an exact
read-only leaf only if no other write can reach it. A mutable leaf can
also be preserved when an inline non-virtual single-return definition in the class
passes the read-only check in `effect_calls.cpp`, with explicit operands,
no nested calls and no other source of writes. Unsafe effects and alias
invalidation still apply (TCB-AGGREGATE-001, TCB-UNSAFE-004).

**Lambdas, as implemented.** No kernel rule, axiom or assumption is added: a call of a lambda is a member call whose callee, the lambda's body, carries no contract, so the body is lowered where the call stands, by the statement lowering every verified body uses, as Clang resolved the call -- for a generic lambda, the specialization it runs (`SPEC.md` EXPR-029, F.13, CONSTRUCT-078, COVERAGE-071, COVERAGE-072; TCB-CALL-001, TCB-CLANG-002). Each operation of the body owes there what it owes anywhere, and each call it makes is a call of the caller's. The correspondence code (`clang/src/closures.cpp`, `clang/src/closure_lowering.cpp`) is trusted for five things. That libclang presents a lambda's call as a call of its call operator whose first argument is the object, a closure local the body initializes from a lambda expression or the lambda expression itself, and the rest the arguments at the operator's parameter positions; `closure_call` follows a call only where the operator's class is that lambda's closure class (TCB-CLANG-005). That the capture list reads as C++ captures it (`captures_of`): each item of the list, split at its top-level commas, is a default, `this`, a name by reference, a name by copy or an init-capture, and the copies `[=]` makes are the capture initializers Clang places at the default. A reference initializer denotes the storage selected at creation. A capture of `*this` takes the receiver's member values and a pack contributes one capture per element. That the body names a captured variable as the variable, so a copy is a place of the closure's own, made where the closure is created at the version the variable has there, which the body's names find only while that closure's body runs, which no write to the source replaces (`Local::captured`, `same_place` and `may_alias` in `clang/src/places.hpp` and `clang/src/aliasing.cpp`), and which a lambda's body called inside another lambda's finds only where it is written inside it; a reference capture is the caller's own place, so its writes, aliases and refinements are the caller's. That a local closure can be called or copied into another tracked local (`closure_escape`), outside every unsafe block, so no call can reach it after what it captured has ended, and it cannot call itself. And that what a call of it may write is found where writes are scanned: the loop write scans descend into a called lambda's body (`mark_write` in `clang/src/write_scan.cpp`, `mark_sequence_writes`), the scans for escaped, unconfined and library-using locals and for casts run over each specialization of a generic lambda's body (`instantiated_lambda_bodies` in `extract_body`), and an expression's sequencing counts a call as writing every local its body names by reference, and as reaching any storage at all where its body calls a function or reaches storage through a pointer or `this` (`lambda_call` in `clang/src/nested_calls.cpp`, `closure_reach` in `clang/src/closures.cpp`). At a call, `exchange_copies` selects the copies of that closure, including record members. Leaving a call restores the previous bindings and control frames. A loop starts from the state of this call. A return leaves this lambda even within a switch. Escaping closures are refused. Regressions include `e2e_lambda_statements`, `e2e_lambda_objects`, `e2e_lambda_captures`, `e2e_lambdas` (checked in each supported standard, with the erased program compiled by Clang alone), `negative_lambdas`, the subset row CONSTRUCT-078 with its refused twin, and the mutation entries `lambda-*`.

For a single by-value init-capture whose whole initializer is a
built-in increment or decrement of a named scalar, `make_initialized`
uses the ordinary update rule at closure creation. A postfix update
captures the old value and a prefix update the new one. Loop and
parameter write discovery visit the initializer's root even when
libclang only exposes its operands as children of the lambda. This
rule excludes multiple captures with unspecified initialization order
(`lambda_updates.cpp`, EXPR-029, CONSTRUCT-078).

The correspondence also covers immediate init-captures and mutable
closures without private captured values (EXPR-029). The bridge reads each
initializer during the sequencing walk, then `make_initialized` binds it
before passing arguments. A reference capture designates the original
place, including its refinement and version. Before the binding exists,
the sequencing walk resolves its initializer and loop discovery follows
the usual `written_storage` chain. Skipping either could preserve an old
value across a write. `e2e_lambdas` and `negative_lambdas` cover these
paths in `lambda_initializers.cpp`, including template specialization.

For a mutable call, the bridge exposes the closure's own places to the
ordinary alias and write checks. A return restores the source names and
keeps the versions written to the copies, even across specializations.
A loop containing the call must carry these versions. The expression
walk counts a call as a potential write to the closure itself, so calling
the same counter twice in unspecified order cannot establish which result
came first. The two `lambda_state.cpp` fixtures check these obligations,
the caller's original place and independent closures (EXPR-002, EXPR-029,
LOOP-005).
For a direct copy into another local, `local_copy_operand` checks the
Clang-selected copy constructor, canonical type and automatic storage
of both objects. Every source must lead back to a lambda expression.
`value_members` gives the copy one logical field per private capture.
For an object copied memberwise, `aggregates::leaf_paths` enumerates
every required leaf. The bridge reads each source version at the time
of copying and prefixes its member path with the capture's field.
Entering the call removes just that prefix, so writes inside a nested
record reach the same member and owe the same refinements as in the
original closure (REFINE-055). These indices do not describe the native
layout. References still designate the same places.
`closure_escape` checks the new local independently. A later call can
change its copies without changing the source's. Loop discovery includes
the new root (`lambda_copies.cpp`, EXPR-029, CONSTRUCT-078).
For C++23 static lambdas the bridge also checks the operator form and
closure class. Clang supplies the closure as operand zero. It has no
captures or implicit object parameter. Argument binding starts with the
next operand (`lambda_static.cpp`, CLASS-012, CLASS-015).
For a scalar initializer, assignment right operand or return expression,
`selected_reading` follows a nested conditional or short-circuit expression
only through arms the current path has selected. Built-in negation stays
in the expression. In a Boolean `if` condition, `lower_condition` evaluates
each selector once and passes its resulting state to the selected operand.
Only that operand contributes effects and definedness obligations. A call
cannot establish this order for a sibling operand (`lambda_choices.cpp`,
`lambda_routes.cpp`, EXPR-002, EXPR-015, EXPR-029).
This extends the trusted Clang correspondence. The kernel, axioms and
trusted assumptions are unchanged.

**Static and thread storage, as implemented.** No kernel rule, axiom or assumption is added (`SPEC.md` E.19, E.20, CONCUR-002, CONSTRUCT-106, CONSTRUCT-107, CONSTRUCT-108; TCB-CONCUR-002, TCB-CONCUR-003). A local of static storage, not thread-local, is admitted where it is declared only when it is a constant C++ initializes before anything reads it: `const`, not `volatile`, of an integer, floating, `bool` or enumeration type, with an initializer C++ itself checks to be a constant expression, so that no initialization runs where it is declared ([basic.start.static], [stmt.dcl]): declared `constexpr`, or a literal, a negated literal or an enumerator, the check a namespace-scope constant's read passes (`initializer_is_checked` in `clang/src/domains.cpp`); the declaration then lowers to nothing, and each read is the value Clang computes, as a namespace-scope constant's read is (`static_local_refusal` in `clang/src/static_storage.cpp`, called from `clang/src/declarations.cpp`; the read in `clang/src/expressions.cpp`). The correspondence code is trusted for that check, which reads `constexpr` among the declaration's specifiers from its tokens before its name and otherwise the initializer's form: a `const` local with any other initializer may be initialized dynamically where it is declared, or from an expression that is no constant expression, so it is refused where it is declared. Every variable of static or thread storage that is not such a constant is refused by name wherever a verified body declares it, reads it or writes it (`shared_storage_refusal`, called from `clang/src/expressions.cpp` and `clang/src/writes.cpp`): any code with access to it, another thread's included, may change it, and with no thread model a sequential fact about it would be one CONCUR-002 forbids. A `thread_local` local, `static` or not, is the one instance its thread has, and only its own function can name it ([basic.stc.thread]); it is admitted where every one of these holds, and refused by name where one does not (`lower_thread_local` in `clang/src/thread_locals.cpp`). Its type is an integer, a floating type, `bool` or an enumeration, not `volatile` and not refined. It has no initializer, or one that passes the check above, so it is initialized before anything reads it and no initialization runs, or throws, where it is declared ([basic.start.static]). It is declared in a verified body's own statements, not in a lambda's body, a clause or a `pure` function's definition. The function's body makes no call of any kind, has no lambda, `new`, `delete` or `throw`, uses no value or local of class type, whose construction, copy and destruction are calls, and declares no class, whose member functions could name it, and no local array except a fixed nonvolatile integer array without declaration attributes (`reentry_in`): nothing then runs the function again before it returns, so no other pass changes the instance while this one runs. And each name of it is followed out through the nodes that still designate it -- parentheses, an assignment or compound assignment whose left operand it is, and `++` or `--` before it -- to one that keeps it in the body: the conversion that loads its value, whose type is its own without qualifiers, `++` or `--` after it, or a statement that evaluates it for its effects alone (`escapes`, `kept`): no address is taken and no reference bound, to it or to an assignment that writes it, so no other thread can reach it. Then where it is declared it is a place holding an arbitrary value of its type, a fresh unknown on every pass, since what an earlier call on the thread left is not followed, and nothing about it survives the call; every write and read after that is this body's own, and loops carry it as any local. A `pure` function, verified or not, whose body declares one is refused as pure, since its value would not be one of its arguments alone (`SPEC.md` PURE-002; `thread_local_in` in `clang/src/static_storage.cpp`, read in `compiler/elaboration/src/elaborate.cpp`). The correspondence code is trusted for reading these from libclang's cursors: a call of any kind, an overloaded operator's and a constructor's among them, as a call cursor, and the load of a value as an implicit node around the name with the name's extent. TCB delta: none in the kernel; the correspondence code named here. Pinned by `e2e_static_storage` (checked in each supported standard, with the erased program compiled by Clang alone), `negative_static_storage`, the subset rows CONSTRUCT-106 and CONSTRUCT-108 with their new diagnostics and CONSTRUCT-107 with its refused twin, and the mutation entries `static-local-*`, `shared-storage-*` and `thread-local-*`.

The confinement check trusts Clang's integer array type to exclude
implicit constructor and destructor calls. It still visits each initializer
for calls and escaping designations. A direct element initializer loads an
integer value even where the syntactic list omits the conversion node.
This extends the correspondence check for CONCUR-002. It confers no
stability on shared mutable objects (`e2e_concurrency`, `negative_concurrency`).

**Volatile integer samples (COVERAGE-048, CONCUR-002).** An initialized,
live integer passed by `const volatile T&` has the ordinary reference
entry requirements. In a verified body without unsafe effects, a direct
load into an unrefined automatic object of the same integer type gives
that local a fresh, unconstrained version. Uses of that local can share
its version. Separate loads have independent versions, even when both
name the same parameter. The bridge checks the exact Clang parameter
and type in `static_storage.cpp` and keeps the observable load in the
runtime projection. The projection regression counts the LLVM volatile
loads and rechecks the proof of the local reads.

The entry value supplies no fact about a sample. The reference itself
cannot be read in a clause or in a pure function. Calls requiring a
volatile argument conversion, volatile pointer reads and volatile
updates remain outside this rule. This model establishes no atomicity,
inter-thread synchronization or freedom from data races.

**Local computations in pure definitions.** The trusted correspondence
between a helper body and its value now includes scalar local versions and
branches (PURE-001 through PURE-007, ARITH-011). For a standalone helper
with these statements, `local_definition` in `compiler/elaboration/src/body_walks.cpp`
requires by-value inputs at the call to the walk. It admits whole unrefined
local scalars, reads of their versions, scalar operations and calls whose
definitions must already have been admitted. A write to caller storage, a
capability, a validation or a library summary would need evidence this
lowering cannot supply. The walk rejects them. The existing definedness walk
visits every branch and every initializer, including unused values.
`TermLowering` substitutes only versions in scope and lowers each choice
to the kernel's selection term. Contract-characterized paths of verified
pure functions retain their existing contract semantics.

The kernel and its assumptions are unchanged. Where a call hides a
selection, automation can ask for a case split on the normalized equality.
The kernel checks both branches and both conversions back to the original
endpoints by equality elimination with reflexivity (EQ-005, EQ-007).
Regressions include `unit_pure_definitions_test`,
`e2e_verified_pure_applications`, `negative_verified_locals`,
`negative_verified_paths` and the `pure-local-*` and `pure-selection-*`
mutations.

**[TCB-CALL-008]** A verified pure function's definition MUST be unfolded only where its preconditions are owed: an application in a specification MUST owe them at its arguments, under the outcomes that select it, and MUST NOT suppose them; a body that is not verified MUST NOT apply one (`SPEC.md` PURE-008).

**Guarded definitions, as implemented.** No kernel rule, axiom or assumption is added: a verified pure function whose contract states preconditions is admitted to the kernel as the definition its body gives, in the same dependency order as every definition, so none is recursive and unfolding one ends (PURE-007), and the kernel checks every goal that unfolds it. The correspondence code is trusted for four things. That the definition is reachable only through a lowering that owes its preconditions: it is kept out of the map of total definitions every lowering consults and recorded apart with the preconditions stated over its parameters (`Program::guarded`, `generate` in `compiler/obligations/src/generate.cpp`), and a term lowering applies it only when asked to (`TermLowering::applying` in `generate_terms.cpp`), which the lowerings of a contract clause, a law, a proof's proposition, a refinement's predicate and a loop invariant ask, each with the definedness walk that owes the preconditions (`specification_terms` in `generate_propositions.cpp`, `Conditions::specification_term` in `contracts_conditions.cpp`); a measure, a proof's argument and the body of a pure function that is not verified do not, so an application there is refused by name. That the walk owes the preconditions at each application, instantiated at the arguments in parameter order, under the `?:` outcomes that select it, and conjoined into what the specification states (`own_sites` and `applied` in `compiler/obligations/src/definedness.cpp`), and that a refinement whose predicate applies one is unvalidatable (RUNTIMECHECK-020). That a verified body's calls of it, its own body's included, are verified calls owing the preconditions on their paths (TCB-CALL-003), the definition being what the body's value is computed from where that path makes the call (`generate_contracts` in `contracts.cpp`). And that a contract's identity across units follows, for each definition it reaches at any depth, whether it is guarded and by what proposition (`CanonicalEncoder::definitions` in `compiler/obligations/src/interface.cpp`; TUBOUND-004). A verified pure member reading its implicit object is a definition over the object's leaves only where the body hands every leaf back at its entry version (`unchanged_object_value` in `compiler/elaboration/src/body_walks.cpp`); a clause applies a member on the implicit object or on a parameter passed by value, projected along the leaf's path, and a call on a reference parameter in a clause is refused by name (`receiver_argument` in `clang/src/call_objects.cpp`). TCB delta: none in the kernel; the correspondence code named here. Pinned by `e2e_verified_pure_applications` (in C++17, C++20, C++23 and C++26, with the erased program compiled by Clang alone), `negative_verified_pure_applications`, the guarded cases of `negative_cross_tu`, the refused twins of `fixtures/verified_pure_applications.cpp` and `fixtures/verified_pure_explicit_object.cpp` in `negative_refused_twins`, and the mutation entries `pure-guard-*`, `clause-member-by-value-only` and `pure-member-unchanged-object`.

---

# 14. Storage, places, regions and logical versions

C++L's storage model is a major correspondence boundary.

A **place** identifies proof-relevant C++ storage. A **logical version** identifies the value of that place after a particular sequence of writes/effects. A **region** identifies the live object/allocation whose storage and lifetime constrain accesses.

**[TCB-MEM-001]** Place identity MUST follow C++ object/subobject identity and MUST NOT be guessed from source spelling alone.

**[TCB-MEM-002]** Every proof-relevant write MUST create or select the correct new logical version.

**[TCB-MEM-003]** Reads MUST observe the logical version current on the corresponding execution path.

**[TCB-MEM-004]** A fact about an earlier logical version MUST NOT be reused for a later version unless a valid preservation argument exists.

**[TCB-MEM-005]** The implementation MUST conservatively account for mutation through references, pointers, captured aliases, globals/statics, callbacks, virtual dispatch, escaped addresses, contained pointer/reference members, foreign code and other C++ access paths.

**[TCB-MEM-006]** The modeled program a body is lowered to under the memory safety profile (the lowering rules of `SPEC.md` 32.10: MEM-047 to MEM-052, MEM-055 on) is source-to-model correspondence, in the correspondence TCB (RFC 0031 MSP-052): a certificate checked against a program that is not the body's proves nothing about the body. The lowering MUST be an allow-list: every cursor kind and every implicit operation Clang exposes is either lowered or refused by name, and none is stepped over, approximated or assumed to do nothing. This implementation lowers in `clang/src/resource_lowering.cpp` and `clang/src/resource_values.cpp`, with dynamic storage and null tests in `clang/src/resource_dynamic.cpp` and `clang/src/resource_null_tests.cpp`, dynamic arrays in `clang/src/resource_dynamic_arrays.cpp`, arrays, subscripts and pointer arithmetic in `clang/src/resource_arrays.cpp`, calls in `clang/src/resource_calls.cpp`, pointer and reference parameters in `clang/src/resource_contract_params.cpp` and `clang/src/resource_references.cpp`, loops and meets in `clang/src/resource_loops.cpp` and `clang/src/resource_meets.cpp`, named contents in `clang/src/resource_contents.cpp`, definedness requirements in `clang/src/resource_definedness.cpp`, class objects, their constructors, destructors and member functions in `clang/src/resource_objects.cpp`, `clang/src/resource_special_members.cpp`, `clang/src/resource_member_functions.cpp` and `clang/src/resource_member_summaries.cpp`, and statements in `clang/src/resource_statement.cpp`, whose statement and expression walks end in a refusal naming the kind for every form they do not admit; every path leaving a scope ends and releases its objects, and every join gives differing contents a join version. A call names its callee by USR, and is covered only where that callee is a definition of the same unit that the compile certifies in the same document (`compiler/driver/src/resource_gate.cpp`, MEM-058): that the definition so named is the one the call runs is correspondence too, as C++'s one-definition rule gives it within a program; symbol interposition at load time, outside C++, is not modeled. A lowered program is a description, not evidence, and a refusal says only that a form is not modeled. Pinned by `unit_resource_program_test` and its refusal table, `unit_resource_dynamic_test`, `unit_resource_dynamic_arrays_test`, `unit_resource_arrays_test`, `unit_resource_calls_test`, and by the `resource-*` rows of `scripts/test-mutations.sh`, which turn each refusal into a skip and each scope end, join version and route into its omission.

Before lowering an erased definition for standalone certification,
`resource_admission.cpp` uses the same storage checks as verified bodies.
The resource checker tracks the designated object. Establishing that
the pointer or reference meets its target alignment also depends on
Clang's layout, the bridge's handling of packed subobjects and its
recognition of alignment promises in written types (DEFINEDBEHAVIOR-011).

## 14.1 Aliasing and disjointness

**[TCB-ALIAS-001]** Two places MUST be treated as potentially aliasing unless C++ semantics and checked evidence establish disjointness.

**[TCB-ALIAS-002]** Type-based alias assumptions MUST NOT be used to establish disjointness where doing so presupposes the absence of undefined behavior that verification is itself required to prove.

**[TCB-ALIAS-003]** Distinct member names do not universally imply disjoint storage. Unions, potentially-overlapping subobjects, base subobjects, `[[no_unique_address]]`, bit-fields and implementation-defined layout require the actual C++ object model.

For VERIFIED-039 and MEM-007, `separate_record_fields` in the Clang bridge
checks two direct fields through lvalue reference parameters of the same
unqualified POD struct. It requires ordinary nonvolatile integral fields,
strictly increasing offsets and no bases, bit-fields or layout attributes.
If the references coincide, the fields occupy separate storage in that one
layout. If they designate different live objects, neither can contain the
other or provide its storage. The write scan and the version update both
use this test. A reference to a scalar can still alias a field, and a
write to one field still reaches that same field through another reference.

**[TCB-ALIAS-004]** A write MUST invalidate every proof fact whose place may alias the target unless the write semantics re-establish that fact for the resulting version.

For two direct, unrefined, nonvolatile integer or Boolean lvalue reference parameters of the same native type, `BodyLowering::write_then` can preserve the other parameter's current value in two cases. Different entry values rule out a shared object. Writing the value already observed through the other parameter preserves it even on a shared object. The other parameter must have held a value on entry. If the target is an output parameter and shares that object, its entry binding consequently denotes that same initial value. An uninitialized actual can only be handed separately under the checks in `assigns_handed`. Where entry values agree and the write may change the observation, its new value remains unconstrained. Neither equality of values nor a shared type establishes identity. The `entry-alias-*` mutations check these distinctions.

**[TCB-ALIAS-005]** Repeated actual arguments that alias the same storage MUST share one post-state model.

**[TCB-ALIAS-006]** Two places MUST be treated as potentially distinct unless C++ semantics and checked evidence establish that they are the same place. Identity and aliasing are separate questions with opposite conservative answers, and both require evidence: treating distinct places as one transports a fact from storage that never held it, exactly as treating aliasing places as disjoint keeps a fact that a write destroyed (`TCB-ALIAS-001`). Where a place is selected by a computed value, its identity includes that value, so selections whose selectors are not established equal are distinct for transporting a fact while remaining potentially aliasing for invalidating one. The Clang bridge states the value of such a selection, and after a write through one selection the value of another, as the case split on the selector values (`selected_value` and `stored_value` in `clang/src/storage_reads.cpp`, `SPEC.md` STORAGE-010): each case stands under the equality or inequality it states, so no fact crosses outside it. It does so only for unrefined integer and `bool` elements of one declaration, with every position tracked and selectors stated again without owing anything (parameters, literals, versions current before the statement, unsigned arithmetic); elsewhere the selection stays an unknown value. The mutation rows `element-value-*` pin each case.

For STORAGE-012, `clang/src/distinct_objects.cpp` reads `&a != &b`, a
conjunct of a precondition between two lvalue reference parameters to one
scalar type, as a truth value the function takes beside its parameters. No
kernel rule, axiom or assumption is added: the precondition requires that
value, the body supposes it with the rest of the precondition, and each
call owes the precondition at the value handed for it, which the kernel
decides. Three things are correspondence TCB. The reading of the conjunct
is one, with the C++ fact it rests on: two live scalar objects of one type
at different addresses share no storage. The value a call hands is
another: `true` where `complete_arguments` reads the two arguments as
names of two different variables or by-value parameters of the calling
body, or where `BodyLowering::may_alias` keeps the two places handed
apart, in `BodyLowering::call_effects`, and `false` everywhere else, so a
call the lowering does not follow owes what it cannot meet. The last is `DistinctContract::apart`,
through which `may_alias` keeps the two parameters apart in the body of the
function whose own declaration states them, and in no other. The truth
values are parameters of the contract's statement, so an interface whose
unit states other pairs records another statement (TUBOUND-004).

For STORAGE-013, `clang/src/pointee_values.cpp` reads `*p` in a clause,
of a pointer parameter to one integer or `bool` object that a precondition
states `readable`, as a value the function takes beside its parameters by
reference. No kernel rule, axiom or assumption is added: a clause over
that value is a clause over one more parameter, the body binds its place
of the object to it at entry and hands back what the place holds at each
return, and a call hands and takes it as it does an object passed by
reference. Three things are correspondence TCB. The reading is one:
`PointeeValues::scan` admits a dereference only under a capability an
earlier clause states of that one object without a condition, and
`old(*p)` and a precondition only under `readable`. The place is another:
`enter_pointees` forms it before the first statement, so every write the
alias model lets reach it (`may_be_pointee`, `invalidate_pointee_aliases`)
leaves it unknown before `return_pointees` reads it. The call is the
last: `hand_pointees` and `handed_pointees` hand only the place of a
pointer parameter of the calling body, at the position the value stands
in the callee's statement, and `call_effects` gives it the post-call
version it gives a place handed by reference. The values are parameters
of the contract's statement, so an interface whose unit speaks of other
objects records another statement (TUBOUND-004).

## 14.2 Effects

**[TCB-EFFECT-001]** A verified effect summary MUST be derived from checked semantics and bound to the exact callable identity.

**[TCB-EFFECT-002]** A call without a sufficient checked effect summary MUST conservatively invalidate every mutable place it may affect.

**[TCB-EFFECT-003]** By-value passing of a pointer, reference-containing object, view, iterator, callback or handle MUST NOT be interpreted as proving that caller storage is unaffected.

**[TCB-EFFECT-004]** `const` restricts particular C++ access paths; it MUST NOT be treated as a global frame condition.

**[TCB-EFFECT-005]** A side effect inside an expression is correspondence code: the Clang bridge lowers each assignment, compound assignment, `++` and `--` whose value is read, and each comma inside another expression, as a step of its own before the statement that holds it, or in a `while`, `for` or `do` condition before each test of that condition, or in a `switch` condition before its one evaluation, in the order its walk lists them, and substitutes the value each yields where it stands (`clang/src/nested_effects.cpp`; `SPEC.md` EXPR-002, EXPR-020). Moving a write earlier than C++ performs it is sound only where nothing else in the full-expression can observe the difference. So a write is lowered only when every other access to its storage in that full-expression is inside the effect, on the other side of a comma that separates them, or in another element of the braced list that holds both, or, where the unit's last `-std=` names C++17 or later, on the other side of an assignment, whose right operand C++17 sequences before its left ([expr.ass]); it is refused otherwise. A mode not named, or named in a form `orders_assignment` in `clang/src/bridge.cpp` does not list, is taken to be earlier, which only refuses more. Where an assignment's left operand has an effect, the value of its right operand is evaluated as a step of its own before that effect, and the assignment must be made from that recorded value, or it is refused. A braced list's element before a later element's effect is evaluated as a step of its own between the two, and the list must be built from that recorded value: where the code building it does not substitute the value for the element, the list is refused, since it would read what the later effect wrote. A read by a condition the route was split on is taken before every effect. Storage is named by declaration after following a reference to the object it designates, and the implicit object and every reference parameter count as one storage, which every such access shares. A write of storage that is not a plain, unescaped local of this body (scalar, array or a class of the program's own with no base), where a call, a pointer, a view or a container is used in the same expression, is refused, because the order C++ gives the call or the indirection is not fixed. So are an effect in an operand `&&`, `||` or `?:` evaluates only on some paths, one whose result is used as an object, one writing through a pointer, and one inside an operand whose evaluation the walk does not model. An error here -- an access the walk misses, or two storages it takes to be apart -- would let an unsequenced modification, which is undefined behavior, or an order C++ does not fix, be verified. Regressions: `e2e_nested_effects`, `negative_nested_effects`, `negative_switch_statements`; mutation entries `nested-effect-unsequenced`, `nested-effect-postfix-value`, `nested-effect-conditional`, `nested-effect-reach`, `nested-effect-do-carried`, `nested-effect-switch-state`, `nested-effect-list-capture`, `nested-effect-list-read`, `nested-effect-ordered-statement`, `nested-effect-ordered-sides` and `nested-effect-ordered-mode`.

**[TCB-EFFECT-006]** A call inside a full-expression that writes what it is handed is correspondence code of the same walk (`clang/src/nested_effects.cpp`, `clang/src/effect_calls.cpp`, `clang/src/effect_steps.cpp`; `SPEC.md` EXPR-002, CONSTRUCT-055, CONSTRUCT-056). A call to a function of the program, or of a third party's header, a system header too (`implementation_entity`, `TCB-SOURCE-010`; `third_party_counter` in `negative_third_party_headers`, mutation entry `third-party-effects`), writes each place an argument passes for a parameter its passing lets it write, and its object where it is a member function that writes it; each is recorded as a write made where the call returns, after its arguments, so a read or write of that storage elsewhere in the full-expression that no comma, ordered braced initializer or C++17 assignment separates from the call is refused, as is an unordered sibling call that may reach the storage where it is not a plain unescaped local; a call whose callee may write through a pointer, a view or unsafe code, storage no argument names, and a written place the walk cannot resolve, are refused wherever the expression evaluates anything else. The statement's own call is written where the statement is lowered and is not recorded. From C++17, a subscript of a built-in array or of a modeled sequence's `operator[]` whose index is such a call evaluates the object first ([expr.sub], [over.match.oper]): the call is lowered as a step of its own with the versions it leaves what it wrote, and the subscript reads or writes the element at the value it returned, which the step binds to a fresh version, owing its bound there; the object is formed after that step, so an object naming storage the call writes is refused, and in an earlier mode the form is refused. A braced list a call takes for a record parameter by value or by `const` reference is formed as a step where the call stands, after its elements, by the same lowering as a local's initializer (TCB-OBJ-010), and the call reads that recorded value; a list an rvalue reference binds is refused. An error here -- a written place the walk misses, an object formed after a call that changed it, or a list formed from another value than the one the call reads -- would let an order C++ does not fix, or a value C++ does not pass, be verified. Regressions: `e2e_braced_arguments`, `negative_braced_arguments`, `e2e_indexed_calls`, `negative_indexed_calls`, `negative_nested_effects`; mutation entries `braced-argument-formed`, `braced-argument-every-path`, `braced-argument-rvalue-refused`, `braced-argument-cleanups-statement`, `call-write-touches`, `call-write-opaque`, `call-write-other-calls`, `indexed-call-ordered`, `indexed-call-object-written`, `indexed-call-step` and `indexed-call-writes-kept`.

The correspondence covered by TCB-EFFECT-006 extends to ordered calls in
assignments, comma expressions and braced lists (EXPR-019, EXPR-020,
VERIFIED-032, VERIFIED-040, STORAGE-010). `assignment_operand` in
`clang/src/writes.cpp` uses Clang's language mode. From C++17 a writing
right operand runs before the left designates its place, including the read
for a compound update. `sequence_evaluated` binds the result once, introduces
the checked effects and fresh versions for possible aliases, then checks
whole-object refinements before the next operand. The continuation forms
subscript obligations inside those bindings. Otherwise a bound could be
proved about an index the execution no longer uses. This changes the
verification semantics to `cppl-verification-15`. It adds no kernel rule,
axiom or trusted assumption. `e2e_sequenced_calls` and
`negative_sequenced_calls` exercise the order and its limits, including a
dispatched call (TCB-DISPATCH-001). Mutations include
`assignment-call-ordered`, `compound-call-before-read`, `braced-call-last`,
`sequenced-call-siblings` and `indexed-call-writes-kept`.

**[TCB-EFFECT-007]** A local declared without an initializer handed by mutable reference to a call is correspondence code (`clang/src/out_parameters.cpp`, `clang/src/calls.cpp`, `clang/src/lowering.cpp`; `SPEC.md` VERIFIED-041, VERIFIED-033, DEFINEDBEHAVIOR-010). Binding a reference gives the local no value, so the call reads it, owed assigned where the call stands, unless the callee assigns that parameter for its caller. Which parameters a function assigns for its caller is read from its definition (`assigned_parameters`): of a non-template, non-member function, a non-`const` lvalue reference to an integer, `bool` or enumeration spelled without an alias, which its body assigns whole, `p = e` with `e` not naming it, before it names it in any other way, on every path by which it returns -- an `if` assigns it where every branch control leaves normally does; a loop, a `switch` or an unsafe block is followed only where it never names it and never returns; a throw owes nothing; a jump, a label, a handler and any other statement refuse the summary. The callee's own lowering, from the same definition, enters each such parameter holding no value with an assignment flag false, so a read of it before an assignment owes the flag, and every normal return owes it assigned, bound where the function returns as a constructor's uninitialized members are (`completed` in `clang/src/lowering.cpp`): both are obligations of the callee's own verification, which the kernel checks. The caller relies on the summary only where the callee is a verified function of this unit, its first declaration among the unit's verified ones and its definition present, neither variadic nor with unsafe effects, and the local is a whole scalar local of this body, unescaped, that no other argument of the call names; it then hands the callee the local's current version, a value nothing constrains, so a precondition on it is not shown, and after the call the local holds the version the call's effect gives it, with its flag true. Anything else keeps the read at the call, refused by name where the local is not shown assigned. What is trusted is that the caller and the callee read one summary from one definition, and that the caller's conditions leave the callee no other path to the local: a summary claiming an assignment the body does not make, or missing a read the body makes, is caught by the callee's kernel-checked flag, which the mutation entries `out-parameter-assigned-value-read`, `out-parameter-branch-merge` and `out-parameter-unsafe-block` show: each makes the summary claim an assignment the body does not make before a read or a return, and the callee's own verification then fails there. With the summary as it is, no valid body reaches the return obligation; it is what keeps a summary error from reaching a caller. An error here -- a summary the callee is not checked against, or a local the callee reaches through another argument -- would let a read of an indeterminate value, which is undefined behavior, be verified. Regressions: `e2e_out_parameters`, `negative_out_parameters`, `negative_uninitialized_locals`; mutation entries `out-parameter-handed-summary`, `out-parameter-handed-site`, `out-parameter-flag-set`, `out-parameter-other-argument`, `out-parameter-branch-merge`, `out-parameter-assigned-value-read` and `out-parameter-unsafe-block`.

**[TCB-EFFECT-008]** A checked arithmetic builtin is correspondence code of the same walk (`clang/src/overflow_builtins.cpp`, `clang/src/nested_effects.cpp`, `clang/src/effect_steps.cpp`, `clang/src/control.cpp`, `clang/src/write_scan.cpp`; `SPEC.md` ARITH-015 to ARITH-017; RFC 0034). A call is read as `__builtin_add_overflow`, `__builtin_sub_overflow` or `__builtin_mul_overflow` only when Clang resolves its name to a variadic function with no fixed parameters, a Boolean result, no definition and a linkage specification at translation-unit scope. A namespaced declaration does not qualify, even with the same signature. Its third argument must be `&x` of a local of automatic storage or a parameter, a reference parameter's referent being what is written, of a standard signed or unsigned integer type or plain `char`, not `volatile`, a bit-field, `bool` or an enumeration, and each operand of such a type whose values the type of `x` all holds, so converting it to that type is exact. The call is then a write of `x` after its operands, recorded as the walk records an assignment's, so an access of `x` elsewhere in the full-expression that nothing sequences against it is refused; it stores the core's wrapping operation at that type of the converted operands and yields the negation of the core's representability test of them where it stands, and owes nothing. Its `&x` is not counted as an escape of `x`, and a loop counts its write of `x` as it counts an assignment's: what is trusted is that the builtin keeps no pointer to `x` past the call, which GCC and Clang document. A call in an operand of an `if` condition's `&&` or `||` is lowered on the route that evaluates that operand; one in an arm of `?:` or on some paths of an operator outside such a condition is refused. An error here -- another function taken for the builtin, a stored value or flag other than the one the compiler computes, an inexact operand conversion, or a write lowered on a route that does not evaluate it -- would let a contract over a value C++ does not store be verified. Regressions: `e2e_overflow_builtins`, `negative_overflow_builtins`; mutation entries `overflow-builtin-declaration`, `overflow-builtin-stored-op`, `overflow-builtin-tested-op`, `overflow-builtin-flag-negated`, `overflow-builtin-operand-converted`, `overflow-builtin-some-paths`, `overflow-builtin-automatic-object`, `overflow-builtin-operand-within`, `overflow-builtin-loop-write`, `overflow-builtin-escape`, `overflow-builtin-route-split`, `overflow-builtin-route-leaf`, `overflow-builtin-statement-read`, `overflow-builtin-representability-split` and `overflow-builtin-disjunction-split`.

**[TCB-EFFECT-009]** A capability a precondition states under a null test is correspondence code of the frontend and of the same walk (`compiler/frontend/src/formal_projection.cpp`, `clang/src/formal.cpp`, `clang/src/control.cpp`, `clang/src/lowering.cpp`, `compiler/obligations/src/contracts_evaluation.cpp`; `SPEC.md` VERIFIED-046; RFC 0035). `p == nullptr || writable(p)`, `nullptr == p || readable(p)` and `p != nullptr ==> writable(p)` are read as one capability of `p` held only where `p` is not null, when the test and the capability name the same parameter; any other combination of a capability with a proposition stays refused. The body holds it only on a route of an `if` condition that a comparison of that parameter with `nullptr` selects where it is not null, as `lower_condition` lowers each route of `&&`, `||` and `!`; a verified body cannot reassign a pointer parameter, so the test stays true on that route. A caller holding it may hand the pointer to a callee that states it under the same test, and not to one that owes it whatever the pointer is. A trusted law may not admit it. An error here -- a test of another pointer taken for this one, the null route granted, or a nullable capability meeting a strict one -- would let a write through a null pointer be verified. Regressions: `e2e_nullable_capabilities`, `negative_nullable_capabilities`; mutation entries `nullable-capability-route`, `nullable-capability-route-direction`, `nullable-capability-strict-callee`, `nullable-capability-same-pointer` and `nullable-capability-trusted-law`.

For a `nullptr` literal passed to a by-value pointer parameter,
`clang/src/passed_objects.cpp` uses that parameter's Clang type and
binds the sole Boolean projection of a fresh pointer to true. This adds
literal recognition and the observation to the correspondence TCB.
For each guarded capability the path walk emits a call precondition
proving nullness on the actual argument at that position (VERIFIED-046).
The structural count and the independent path reconstruction in
`coverage_values.hpp` and `coverage_partial.hpp` require that claim.
The latter also checks that the pointer observation is literally true.
A strict capability still needs storage. No axiom or kernel rule changes.

For the built-in address of a live, initialized, immutable automatic
integer passed directly to a pointer-to-const parameter (VERIFIED-037),
`passed_objects.cpp` checks the declaration, type and local binding. The
pointer aggregate carries the false nullness projection and a separate
local place with its current version. The latter identifies storage and
has no corresponding kernel projection. The path walk matches it to the
current binding and derives one readable element from C++ semantics.
The independent coverage pass reconstructs the bound, including when
the capability is guarded by a null test. Each requested count must fit
that one element. This rule grants no write, no permission for another
pointer and no claim about the result of reading the object.

## 14.3 Element observation

An array element read at a symbolic index is modeled by the indexed observation defined in `FOUNDATIONS.md` §45. The formal observation is total, so the correspondence between it and the C++ subscript carries the definedness requirement.

**[TCB-ELEM-001]** The claim that a C++ subscript expression denotes the element observation of that array's modeled value at that index term is a correspondence assumption. Selecting the wrong subject, the wrong index term or the wrong element type is a correspondence-TCB defect.

**[TCB-ELEM-002]** The extent used in the bounds obligation MUST be the extent of the accessed array's own C++ type, including when that extent is symbolic under a template. An extent taken from another array, another specialization or a capability MUST NOT be substituted for it.

**[TCB-ELEM-003]** The index term used in the bounds obligation MUST be the same formal term the observation is formed at. Reconstructing, renormalizing or re-deriving the index separately for the two uses is a correspondence-TCB defect, because a proof would then bound a term the read does not use.

**[TCB-ELEM-004]** Forming an element observation MUST NOT contribute bounds, liveness, initialization, readability or writability evidence. Totality of the formal observation is a typing property only, and MUST NOT be reported as definedness of the C++ access.

**[TCB-ELEM-005]** Element observation is a read model. It MUST NOT be used to write an element or to create a logical version; writes remain governed by §14.

---

# 15. Memory capabilities

C++L memory propositions such as `readable(...)` and `writable(...)` describe proof-relevant access validity defined by `SPEC.md`.

The implementation MAY check these through a dedicated capability calculus rather than the general logical kernel, but that does not make them untrusted implementation detail.

**[TCB-CAP-001]** Any checker or flow analysis whose incorrect behavior can grant an invalid memory capability is part of the end-to-end TCB for memory-safety claims.

**[TCB-CAP-002]** A capability MUST arise only from semantics that establish it, from checked proof/contract evidence, or from an explicit trusted assumption permitted by `SPEC.md`.

**[TCB-CAP-003]** "Needed by the operation" is not evidence. The verifier MUST NOT insert a capability hypothesis merely because a dereference or write requires one.

**[TCB-CAP-004]** Non-nullness MUST NOT imply lifetime, provenance, bounds, alignment, initialization, readability, writability, ownership or uniqueness.

**[TCB-CAP-005]** Capability state MUST be invalidated or updated when lifetime transitions, may-alias writes, unknown effects, deallocation, object replacement or other relevant C++ events can invalidate it.

**[TCB-CAP-006]** Pointer dereference and subscript checking MUST consume the capability/bounds/lifetime facts required by `SPEC.md`; omission of such a check is a correspondence-TCB defect.

The pointer-region correspondence in `clang/src/formed_places.cpp` also
covers a subscript on the one object named by `readable(p)` or `writable(p)`
(VERIFIED-038, VERIFIED-046, VERIFIED-047). The bridge supplies the count one
and keeps a folded index in the full unsigned domain of its place step.
This extends the correspondence TCB to this access form. At a reused place
the bound of the current grant still applies, even after a wider access.
An inner array keeps its own extent. The null test selects a route and
supplies no grant of its own. No kernel rule or axiom is added.

The trusted access resolver also recognizes built-in `*(p + i)` and
`*(i + p)` as the element selected by `p[i]` (MEM-003, DEFINEDBEHAVIOR-007).
It checks the canonical pointer type or the array element type and keeps
the named root, index and extent. A pointer still needs the applicable
grant. The strict element bound excludes a one-past dereference. The
correspondence depends on preserving the index and the original storage
version in both operand orders. No independent pointer value, kernel rule
or assumption is introduced.

**[TCB-CAP-007]** Bounds proofs that are represented as formal arithmetic propositions MUST still be checked by the formal proof machinery; capability tracking MUST NOT silently decide arithmetic facts it is not specified to decide.

**[TCB-CAP-008]** A `trusted law` that admits a memory proposition expands the trusted-assumption closure; it does not change runtime memory or create a runtime validation.

**[TCB-CAP-009]** A verified call MUST consume every capability its callee's contract states, exactly as it owes the callee's precondition (`SPEC.md` VERIFIED-013, VERIFIED-043): the caller holds a capability of the same kind on the pointer it passes, and where either side states an element count the callee's is proved no larger than the caller's. A caller that passes a pointer it holds nothing for, or a larger region than it holds, hands the callee storage the proof never established it may access. This implementation checks the kind and the pointer in the obligation layer's path walk (`compiler/obligations/src/contracts_evaluation.cpp`, correspondence TCB) and states the count comparison as an ordinary obligation the kernel decides. No capability of the contract is held once unsafe code ran on the path: that walk refuses a call that owes one after a block of the body itself, and the bridge one after a call that ran unsafe code (`ended_capability` in `clang/src/unsafe_calls.cpp`, TCB-UNSAFE-004).

**[TCB-CAP-010]** A capability MUST grant no more access than its access path permits: `writable` of a pointer to `const T` or of a span of `const T` is refused where it is stated (`SPEC.md` VERIFIED-036, STDMODEL-016), so a const view never carries write access because the storage behind it could be written. A capability over zero elements designates nothing and MUST NOT be used to conclude anything of its pointer, non-nullness included; the data pointer of an empty container is a valid argument for it (`SPEC.md` STDMODEL-017). The first is checked in `build_capability` in `clang/src/formal.cpp` (correspondence TCB); the second holds because a capability is supposed on its own channel and never reaches the kernel as a proposition about its pointer's value (RFC 0014 §10). Both are pinned by `negative/containers.sh` and `e2e/containers.sh`.

## 15.1 The resource certificate checker

The memory safety profile's resource verdicts (RFC 0031; `SPEC.md` 32.7) are decided by one small checker, `resource/src/check*.cpp` with `resource/src/terms.cpp` and `resource/src/state.cpp`, behind `resource/include/cppl/resource/check.hpp`. It links the kernel and nothing of the compiler, and `tests/architecture/resource_boundary.sh` checks both what its sources and the reviewed library models' include and what their libraries leave for another component to define. A bare-name include passes only where that header lives beside the file including it, in its own directory under `resource/`; `tests/architecture/resource_boundary_fixtures.sh` shows the check refusing another component's header by its path or by a bare name, a private header from another directory and a link out of the tree. `cppl-recheck --resource <certificate>` runs it (32.3).

**[TCB-RES-001]** The resource checker is part of the TCB of every resource verdict, as TCB-CAP-001 requires: it alone accepts a certificate, and nothing reports a resource verdict it has not checked (RFC 0031 MSP-055). It takes the modeled program, chooses each node's rule by the node's operation, derives every proposition owed itself, replays every ghost step, and requires every node and edge to be covered once; a producer's derivations are never read. It depends on the kernel's terms, propositions and `type_of`, and on no producer of certificates (front end, Clang bridge, elaboration, obligations, automation).

**[TCB-RES-002]** That a modeled program is the source's -- every potentially evaluated operation a node, implicit calls, destructors and exceptional cleanup included, every way control leaves a node an edge, each type's leaves as `SPEC.md` MEM-009 lays them out, and each storage's kind and release form -- is source-to-model correspondence, trusted and the lowering's (RFC 0031 MSP-052). The checker refuses what it can see: a throwing allocation or a call of a callee that may throw without an exceptional edge, an unwind its contract does not allow on a reachable path, a release by another form, and a return still holding automatic storage. It cannot see an operation the lowering omitted. A covered call assumes that the unit's own definition, which the call is checked against by its identity, is the one that runs: the one-definition rule gives that within C++, and symbol interposition in a shared object, outside C++, breaks it (the baseline's `load-time-binding`, RFC 0032 CLI-030). It also assumes that the compiler gives no definition or call it covers a library function's meaning: the lowering refuses a function reserved to the implementation by its C language linkage, its namespace or its name (`SPEC.md` MEM-052, MEM-058), the last by a table of the names the C standard library declares, which C++ reserves at global namespace scope whatever the linkage (`clang/src/resource_reserved_names.cpp`, C17 clause 7 and the C23 names C++26 incorporates), since libclang does not say which declarations Clang treats as builtins. That the selected compiler gives a library meaning only to a declaration with C language linkage or in namespace `std`, as Clang does in C++, is part of this correspondence. For `new` and `delete` (`SPEC.md` MEM-056) the program models the library's allocation and deallocation functions: a unit that declares one of its own, or that a header defines anywhere but as one of the library's non-allocating placement forms, is refused by name, and a replacement another translation unit defines, which no compile of this unit sees, is a trusted assumption: that it behaves as C++ requires of it ([new.delete.single], [res.on.functions]), giving storage no live object uses, throwing `std::bad_alloc` or returning null only as its form allows, and taking back exactly what `delete` gives it. Whoever links a replacement establishes this; where it does not hold, the program is undefined and the coverage of a function using `new` or `delete` establishes nothing. The reason of the `checked` verdict of a function that makes or deletes dynamic storage names this assumption (`SPEC.md` MEM-056). It does not make the verdict conditional: in an executable's closed claim every unit linked is one the command compiles, where a replacement's definition is not covered, or a link input the profile refuses (MEM-043, MEM-044), and a modular claim is open over every other unit.

**[TCB-RES-003]** A proposition a rule owes is met by the node's context, compared by spelling, or by an obligation of the proof evidence whose goal is exactly the proposition's closure (`SPEC.md` MEM-020) and which `cppl-recheck` found proven by the kernel. Evidence proven relative to trusted premises makes the verdict conditional and names each premise (MEM-022); an assumed or refused obligation meets nothing. A closure speaks only of the values of each logical variable's type, so the checker holds what a rule gives a variable to that type: the value assigned, a call's results, and the old value that each of these and a read saves, in a variable of its own type (MEM-020). That a read gives a value of its object's type is correspondence (TCB-RES-010).

**[TCB-RES-004]** Imported summaries, asserted summaries and trusted boundaries (`Assume`) are trusted assumptions, each named in a conditional verdict and never promoted. An asserted library model whose implementation identity begins `cppl-model:` is accepted only where it equals an entry of the reviewed catalog exactly, so the model a verdict rests on is the reviewed one and not one a producer wrote.

**[TCB-RES-005]** The checker's agreement with the resource calculus of `formal/rocq` is not yet established. The plain Coq development (`formal/rocq/Resource*.v`) states a semantics of the 23 operations, with the executions in which each is not memory-defined (a `require` where its proposition is false), and proves with no axiom the soundness with the frame (MEM-016) of its own statement of the rule of each operation and of each ghost step -- the call rule for a callee that meets its summary, `Assume` under its boundary's trust assumption, and `Return` and `Unwind` only in that they have no transition -- and their composition over every finite execution prefix from a valid entry state, for a structurally covered certificate every node of which is derived by those rules and whose owed propositions its contexts entail (`ResourceCall.derived_prefix_sound`). For a program of checked functions and imported or asserted summaries whose certificates evaluate no term over a ghost parameter (`ResourceErasure.op_ghost_free`), it proves that every call of a checked function meets the function's contract, and that every finite execution prefix, recursive calls included, keeps the invariant and reaches no operation that is not memory-defined, assuming only that the imported and asserted summaries are met, which includes that such a callee keeps the leaf values of the caller's initialized chunks it was not given (`ResourceProgram.checked_meets`, `ResourceProgram.program_prefix_sound`). A read of one leaf returns the value the leaf holds. The rules carry MEM-062's conditions on the contents of a version (`fn_contents`) as the checker states them, and the invariant those theorems keep includes the contents: every rule, ghost step, arrival and call keeps them, `Assume` under its boundary's trust assumption, which for the contents includes that the boundary reinterprets no region the state holds a chunk in, and the equality a read of one leaf at a named version adds holds after the read (`ResourceProgram.program_read_fact`), given that a named store stores its variable's value (TCB-RES-008). A call's hand-over is proven with the checker's alternatives: an authority required with an unspecified release form is met by the caller's authority for the region whatever its form and given back in that form, and a guarded requirement by the same guarded resource, by a null fact for its pointer, or by its provenance with its chunks, authorities and extents held unguarded (`ResourceHandOver.call_sound_hand_c`). Where every node has the edges the checker requires of it, every transition an execution takes from a node it reaches is by one of them (`ResourceProgram.program_step_has_edge`). `ResourceCheckProgram.check_program` transcribes the checker: the rule of every operation, the ghost steps, calls, exits, edges, the entry, the discharges, and its tests of scopes, types and freshness. What it accepts is well formed (`ResourceCheckProgram.check_program_wf`), so every finite execution prefix is memory-defined and keeps the invariant, what stored leaves own included (`ResourceCheckProgram.checked_prefix_sound`), given an oracle that affirms for a discharge by evidence only what holds wherever the node's context does (`ResourceCheckProgram.oracle_sound`) and that the imported and asserted summaries are met (`ResourceStoredProgram.imports_meet_s`). It refuses every `Assume`, which the checker accepts with a conditional verdict, and it leaves out the checker's bounds on sizes and machine integers, the binding, the digest and the comparison with the reviewed catalog. A certificate can be given to the transcription itself. A compile under the profile whose environment names a file in `CPPL_CAPTURE_RESOURCE` appends to it one record of each certificate its checker decides: the evidence, the certificate and the verdict (`compiler/driver/src/resource_capture.cpp`; a record that cannot be written refuses the compile, and with the variable unset nothing is written and nothing changes). The reference resource checker (`resource/reference`) is the program extracted from `ResourceReference.reference_check`: it reads a record into the model's own types (`ResourceReference.d_snapshot`) and decides it by `check_program` with the oracle `ResourceEvidenceOracle.evidence_oracle`, under which evidence obligation `n` discharges a proposition exactly when it rests on no premise, states the closure of the context and the proposition over the logical types of the function that uses it, and the model's kernel procedure (`ReplayExecution.replay_execution_check`) accepts its proof. `formal_resource_reference` gives it the records of the memory-safety fixtures' compiles and fails on one whose certificate the checker accepted, within what the transcription covers, and the procedure refuses; no disagreement is waived. Of each such record this establishes that the procedure the theorems are about accepted the certificate read, with every discharge by evidence it took proven by the kernel (`ResourceReference.reference_accepts_checked`), so the acceptance of that certificate does not rest on the checker deciding as the transcription does. It rests instead on the writer of the record and its reader, which are the correspondence between the checker's data and the model's and are reviewed (each former is written under the name of the model's constructor it is read into, and each enumeration's order is asserted where it is written), on the extraction and the OCaml toolchain as for the extracted evidence checker, and on the checker alone for what the transcription leaves out. It is a check of each recorded certificate and not a proof about the checker: nothing is established of a certificate no record was checked for, no compile runs the reference checker, and the records of the fixtures hold 17 of the 23 operations and 7 of the 12 ghost steps and no stored leaf (TCB-RES-011). The oracle's connection to the evidence is proven for the valuations of a function's logical types: a discharge by evidence gives its proposition at every valuation of those types that satisfies the context, in every model of the kernel's context (`ResourceEvidenceOracle.evidence_uses_typed`). `oracle_sound` asks for the proposition at every valuation, of those types or not, and a proven closure does not give that (`ResourceEvidenceOracle.typed_closure_not_total`), so the conclusions above do not follow for this oracle. For it the same conclusions are proven over the executions whose logical variables have values of their types (`ResourceCheckTyped.checked_prefix_sound_typed`, `checked_entry_defined_typed`, `checked_entry_sound_typed`, `checked_read_fact_typed`, `checked_step_has_edge_typed`), from a hypothesis that this oracle meets (`ResourceCheckTyped.evidence_oracle_sound_typed`) and that `oracle_sound` implies (`ResourceCheckTyped.oracle_sound_is_typed`). Every step of such an execution leaves every variable at a value of its type (`ResourceTypedProgram.step_typed`): an assignment by the kernel's typing of its term, a call by the types of the callee's results, and a read as TCB-RES-010 states, which is an assumption where the model does not prove it. The imported and asserted summaries are assumed to be met there for arguments of the summary's types only, and by callees whose results have the types the summary gives them (`ResourceTypedProgram.imports_meet_t`). So for a record the reference checker accepts it is proven, with no hypothesis on the evidence, that every such execution of the program the record states is memory-defined and keeps the invariant, in every model of the kernel's context that the record's definitions make in which those summaries are met (`ResourceReferenceSound.reference_accepts_defined`, `ResourceReferenceSound.reference_accepts_prefix_sound`). That the checker decides as the transcription does on every certificate, and the correspondence tables that hold the checker and the calculus to one another, therefore remain unmet requirements (`STATUS.md`, "Memory model status"). Until they are met, a resource verdict rests on review of the checker against `SPEC.md` 32.7, and no claim of RFC 0031 that requires MSP-035, MSP-036 or MSP-049 is made.

**[TCB-RES-006]** A certificate reaches the checker as text (`compiler/artifact/include/cppl/artifact/certificate.hpp`), read as the evidence is: the reader is trusted only to reject (TCB-RECHECK-002). It reads with the evidence reader's own tokens, bounds and kernel formers, holds a list of numbers to `kMaxVariables`, and accepts only a text whose canonical writing (`write_certificate`) is the file byte for byte, so the certificate checked is the one the text denotes; each operation and ghost step has a tag of its own, and a variant the calculus gains fails to compile until it has one. The evidence a certificate binds is named by the SHA-256 of its bytes, which `cppl-recheck` computes from the bytes it rechecked (`artifact::evidence_digest`, the compiler's digest of `compiler/source`). The checker is told each obligation's goal and what the kernel made of it there and nowhere else (`artifact::certificate_evidence`): proven, proven relative to the premises named, or unproven for a trusted assumption or a refused proof; evidence the kernel refused names no definitions, and every certificate bound to it is refused. The catalog the checker compares asserted library models with (TCB-RES-004) is built there too (`artifact::library_catalog`): for each asserted import whose implementation identity parses as a model key (`cppl-model:`), the reviewed summary `resource/models` states for it under the configuration the certificate's binding names (`library-models=`), so a model of another configuration, a key the table has no summary for, or a model stated otherwise than reviewed is refused (MEM-019). `artifact::check_certificate` is the one call `cppl-recheck` makes, and the unit test makes the same one.

**[TCB-RES-007]** A rejected verdict may carry a `Lapse` (`resource/include/cppl/resource/certificate.hpp`): for a refused read, write, offset, member access, launder, end or release through a pointer whose region and generation the node's input holds no live chunk of, the function, the node, whether an `End` or a `Release` did it, and which node, found by `resource::lapse` (`resource/src/check_lapse.cpp`) among the node proofs that reach the refused node, where exactly one does (RFC 0031 section 10, MSP-003). It is diagnostic data alone: it is computed only after a node is refused, and nothing reads it to decide a verdict. After a refusal the compile-local gate reads it at most to choose which function of the refused certificate it removes first, and every function the compile covers is covered by a certificate the checker accepted, so an absent or wrong lapse changes no verdict, only the text a refusal shows and which function is removed first. The certificate producer gives the same data where it refuses (`obligations::produce_certificate`), and the compile-local gate (`compiler/driver/src/resource_gate.cpp`) maps its nodes to source locations to say where the access stands and where the object's lifetime ended or its storage was released. `unit_resource_check_test` pins the lapse of each refused access, its absence for other refusals and for an accepted certificate, and `e2e_memory_safety_profile` the text.

**[TCB-RES-008]** A modeled program may name the contents of a version by a logical variable (`Function::contents`, `SPEC.md` MEM-062), and the checker then derives, at a read of one leaf at that version, that the value read equals the variable (`resource/src/check_contents.cpp`); a certificate only cites the equality, and a certificate that claims one the checker did not derive is rejected (`unit_certificate_mutation_test`). The checker keeps the contents one value: it refuses an assignment of the variable while a chunk or guarded resource holds the version, a read, call or saved variable landing in it, a named store of other than exactly one leaf, and a named version given by a call's instantiation, a contract or a trusted boundary. A join version, where routes meet or at a loop's head, is named only through a revision of a chunk to it, which the checker refuses unless the chunk's own version is named and no other chunk holds the join version, and which owes that the two variables are equal (`resource/src/check_joins.cpp`, MEM-061); the lowering's `Assign` of the join's variable on each route is checked like any other, so naming a join adds no correspondence, and the facts the certificate producer proposes and keeps at a meet (`compiler/obligations/src/resource_invariants.cpp`) are an untrusted producer's choice, each owed and proven like any other. That a named write or lifetime start stores the variable's value -- the lowering assigns the variable the value written just before it (`clang/src/resource_contents.cpp`), a write to a scalar member of an automatic class object among them, which the lowering makes a leaf of its own first (`clang/src/resource_arrays.cpp`, MEM-066), and a parameter's variable stands for the argument its object begins holding -- is source-to-model correspondence, trusted and the lowering's as TCB-RES-002 states; a lowering that named the wrong variable would let a bound stand on a value the object does not hold. The Rocq development states the names (`fn_contents`) and the checker's conditions on them in its rules, and takes this correspondence as a premise of every execution step it reasons about (`stores_named`: a named write or lifetime start stores its variable's value); it does not state the lowering that chooses the variable (TCB-RES-005).

**[TCB-RES-009]** A modeled program with a cycle is covered only where the ordinary verification of the same definition proves that each of its loop statements ends (`SPEC.md` MEM-060): its claim proven outright, every obligation `PROVEN` by the kernel with no premise, and each loop statement's `decreases` descent among them (`compiler/driver/src/termination_evidence.cpp`). The resource checker does not check termination: the coverage relies on the kernel's proofs and on the correspondence the baseline already trusts -- that the bridge (`clang/src/loops.cpp`), elaboration and the generation of the descent obligations (`compiler/obligations/src/contracts_termination.cpp`) model the loop the runtime program runs, and that erasure keeps each loop statement's position (ERASE-018). The admission ties the proof to the runtime definition by USR and by the presumed position of every loop statement (`clang/src/resource_loops.cpp`), and refuses a definition with internal linkage, a loop in a macro's expansion and two loop statements at one position, where that tie names no one statement. The verdict stays `checked`, since the proof rests on no assumption, and its reason names the loops whose termination it relies on. A measure that the certificate states and the resource checker checks itself would remove this reliance and is not implemented.

**[TCB-RES-010]** An operation whose behavior C++ defines only under a condition on its operands is preceded in the modeled program by a `require` of that condition (`SPEC.md` MEM-017, MEM-063), which the checker owes where it stands, met by the context or by evidence the kernel proved, and adds to the context after it. That the lowering requires every such condition, at the types Clang resolved after the promotions and the usual arithmetic conversions, and states it as C++ states it -- a signed `+`, `-`, `*` and unary `-` whose exact result the type holds, a `/` or `%` by other than zero and not of the least value by `-1`, an integral conversion to a signed type that holds the value -- is source-to-model correspondence, trusted and the lowering's (`clang/src/resource_definedness.cpp`) as TCB-RES-002 states: a lowering that omitted a `require` would let an undefined operation stand in a covered function, and the checker cannot see a condition the program does not state. The certificate binds the program it carries, so a document whose program lacks a requirement is a certificate of that other program (`unit_certificate_mutation_test` pins this); the compile certifies the program its lowering gave. A read's value and a parameter's contents are logical variables of the object's type, and the kernel bounds each by that type's range (KERNEL.md 12); that the value an object holds is in its type's range is C++'s ([basic.fundamental]) and the lowering's typing of each variable is the correspondence. The conditions are the lowering's own: nothing the ordinary verification proves of the same operation (`compiler/obligations/src/definedness.cpp`) is consulted. The Rocq development states `require`, memory-defined exactly where its proposition holds, owed by its rule and added to the context after it. Its theorems over values of the variables' types (TCB-RES-005) assume two things that TCB-RES-008 does not cover, since that row speaks only of what a named store stores: that an execution starts at arguments of the types of the function's logical parameters, a parameter's contents among them, and that every `read` it takes gives a value of the type of the variable it is read into (`ResourceTyped.read_typed`), of one leaf or of several and whatever the type. For one leaf read into an integer type the second says exactly that the integer the leaf holds is in the type's range (`ResourceTyped.read_typed_range`). It is proven and not assumed of two reads (`ResourceTyped.read_step_typed`): one leaf into an unbounded integer, and one leaf at a version whose contents a variable of the same type names, the latter from TCB-RES-008's premise. The development does not state the lowering's choice of conditions (TCB-RES-005).

**[TCB-RES-011]** A pointer stored in a leaf, and the storage it owns, are a stored leaf of the resource state (`SPEC.md` MEM-070, MEM-071): a linear atom holding the leaf's chunk, open with the pointer variable whose value it holds, or closed over what it owns -- `n` leaves of a dynamic block, their chunk at permission `1` and its release authority, named by no region variable. `store`, `read-stored` and the steps `close`, `weaken` and `unhold` are the checker's own rules (`resource/src/check_stored.cpp`); a closed leaf is never dropped, an authority it owned (`owned`) is never dropped, and a summary's leaves are closed and matched exactly, so a leak of owned storage is refused on every exit. The Rocq development states the stored leaf over a machine whose leaves hold pointer values, with its validity clause (`ResourceStored.valid_s`: the leaf's value is the opener's, or null, or the first leaf of a live dynamic block of the owned shape counted with its authority), and proves the two rules and the steps sound (`ResourceStoredRules.stored_rules_sound_s`, `ResourceStoredRules.owned_rules_sound_s`, `ResourceStoredRules.ghosts_s_sound`) and so every finite execution prefix of a program derived by them (`ResourceStoredProgram.program_prefix_sound_s`). What is trusted: that the checker derives a stored leaf as the model's procedure does, as TCB-RES-005 states of the checker as a whole. That a member the lowering reads or writes is the leaf the source's member names, and that a class's leaves are laid out as MEM-009 states, remain TCB-RES-002's.

---

# 16. Refinement correspondence

Refinement types have verification identity but erase to their base representation. Soundness therefore depends on checking semantic validity at every crossing and mutation point required by `SPEC.md`.

**[TCB-REFINE-001]** Every base-to-refinement introduction MUST generate the complete semantic-validity obligation for the destination refinement.

**[TCB-REFINE-002]** Recursive semantic validity of refinement-bearing members, elements and bases MUST be propagated exactly as specified by `SPEC.md`.

**[TCB-REFINE-003]** A refined parameter's entry validity is an entry premise of the verified claim; unverified construction history MUST NOT be treated as proof of invalidity or validity beyond the boundary rule defined by `SPEC.md`.

**[TCB-REFINE-004]** A mutation affecting a refinement-bearing place MUST invalidate stale membership facts and establish the destination validity required for the new logical value.

**[TCB-REFINE-005]** Equal erased representation MUST NOT manufacture refinement evidence.

**[TCB-REFINE-006]** Indexed-refinement identity and argument substitution MUST use resolved semantic identity, not textual spelling.

For a record-valued alias template, libclang can report the underlying
record declaration. The bridge follows the resolved template reference
and the alias's physical declaration identity. Dropping that step let a
return of a record containing 99 pass a declared bound of 4. The test
in `negative/dependent_records.cpp` keeps an explicit true postcondition
so the independent result obligation is observable. A separate check
excludes parameters with mutable subobjects from symbolic index sources
(DEP-002, DEP-006). Quantifier conversion also passes the known aliases
to the field conversion so the quantified range includes nested predicates.
The mutations `indexed-record-identity`, `dependent-index-mutable-member`
and `quantified-record-members` exercise these translation checks.

For an index computed during alias substitution, the bridge relies on
Clang's operand types and the statement boundaries it exposes. An update
computes at the promoted type before storing the converted result. A
condition declaration lasts through that iteration's increment. Skipping
an initializer or retaining the previous binding can change the predicate
that reaches the kernel (`refinement-header-initialization`,
`refinement-condition-scope`, `refinement-update-computation-type`,
`refinement-update-storage-conversion`).

For mathematical collections, the bridge pairs each indexed argument
with its own resolved template reference in source order. The declaration
and expression extent must agree, and every reference must be accounted
for. Interchanging the bounds of a key and a mapped value would change
both the caller's obligation and the fact obtained from a lookup
(CXXTYPE-006, CXXTYPE-015, `indexed-collection-order`).

For an index supplied by an earlier binder, the bridge checks the resolved
family, argument slot, parameter identity and lossless conversion. The
zero in the alias marker has no logical meaning. Each synthetic lookup
binder increases the distance to the original parameter by one. A stale
distance could capture a key and state a different predicate (DEP-006,
`collection-index-depth`, `collection-index-conversion`). A refined
index must satisfy its domain even when the collection is empty. The
producer removes the synthetic key binders and checks that shifting back
restores the original domain before charging it outside element membership
(`collection-index-domain`, `collection-index-lookup`).

**Calls in collection indices (DEP-009, PURE-005, ARITH-011).** A call
can expand into the existing typed operations of a bound. Clang identifies
the selected definition by its USR and physical declaration. The bridge
binds the actual arguments before entering the definition's parameter
scope. Even an ignored or conditionally used computed argument must be
defined at the call. A reflexive comparison of that argument guards the
result so that ordinary definedness checking sees it before either arm.
Every expanded definition must independently enter the kernel's unguarded
definition table before the compiler checks any claim. A pure marker
alone supplies no such authority. The tests remove this requirement and
the argument check independently (`index-definition-admitted`,
`index-definition-required`, `index-definition-forwarded`, `index-call-eager`).

**Constant indices (PURE-008, REFINE-015, DEP-009).** A Clang constant
value establishes no C++L precondition. The bridge records guarded
declarations by Clang USR, including membership premises on refined
parameters. For an index that can reach a guarded call the interpreter
checks the selected path through substitutions, default arguments and
called bodies. A selected call requiring a guard is refused. A skipped
arm owes no guard. The independent Clang fallback cannot override this
refusal. It must see the selected definition, including a template
specialization. The initializer of a function pointer cannot stand in for
that definition (`index-constant-target`, `index-constant-wrapper`,
`index-constant-scope`, `index-constant-alias`,
`index-constant-fold`, `index-constant-contract`,
`index-constant-refinement`, `index-constant-interpreter`).
Verification semantics `cppl-verification-23` invalidate earlier interfaces
and cached judgments (TUBOUND-005, TUBOUND-013).

**Collection index scope (DEP-009, CONTRACT-009, CONTRACT-019).**
Explicit narrowing keeps the converted value even after a later widening.
A position inside a type denotes the same parameter as an expression
reference in that scope. This applies to every argument of a computed
index, nested projections, equality operand types and quantifier binders.
Each binder's type sees only earlier binders. Introducing a result slot
or an entry snapshot used to move just the ordinary references and could
prove a false contract. Elaboration, entry scoping and path lowering now
visit these type references together with the value references. Proof
arms also account for a hidden induction subject and its predecessor.
The kernel checks the resulting statement and cannot detect a producer
that chose the wrong source binder. The regressions include
`collection-void-result`, `collection-entry-values`,
`collection-index-equality`, `collection-induction-index` and
`collection-zero-index`.

**[TCB-REFINE-007]** Erasure of refinements MUST preserve the base representation and MUST NOT add hidden validation or runtime tags.

**[TCB-REFINE-008]** A declaration collision caused by refinement erasure MUST be diagnosed rather than relying on an ABI distinction that does not exist.

**[TCB-REFINE-009]** Deriving that a value read from storage satisfies that storage's declared type MUST rest on closed accounting: validity established for the version by which the storage entered the modeled state, and the same requirement charged at every operation that may establish a later version. The set of those operations MUST be established rather than assumed, and where it cannot be, the derivation MUST be withheld and the storage invalidated conservatively or the body refused.

For a reference to a built-in array, the Clang bridge follows aliases of the
reference and of the array before reading the written element type. The
canonical array gives its extent but has lost the element's refinement.
`reference_value_type` and `written_array_element` preserve the predicate
on each projection, including nested arrays. When refinements are in scope,
a missing written element type prevents verification. The ordinary entry,
write and call checks then cover each element, including writes through an
unrefined alias (`SPEC.md` REFINE-055, REFINE-060, REFINEOBL-002).
`negative_refined_references` checks each of those boundaries.

Indirection does not by itself disqualify storage — what disqualifies it is a writer the model cannot account for — but an alias is never itself evidence. A pointer to a refined type erases to a pointer to its representation, so the pointer value says nothing about what the pointee holds, exactly as equal erased representation is not evidence of a refinement (`TCB-REFINE-005`). An implementation MAY therefore close the accounting for storage reached through an alias, and MUST NOT treat having reached it through one as the accounting.

The derivation states a fact about the current logical version and never a new obligation. Demanding the predicate again where the value is read would charge one refinement crossing twice (`SPEC.md` REFINE-060, REFINE-061, REFINE-062).

---

# 17. Arithmetic, conversions and undefined behavior

A proof about C++ execution is meaningful only when the formal model matches the selected C++ semantics on the admitted domain.

**[TCB-ARITH-001]** Machine-integer operations MUST be lowered only to formal primitives whose semantics match the resolved C++ operation for every admitted operand.

**[TCB-ARITH-002]** Signed overflow, invalid division, invalid shifts, invalid conversions and other undefined/erroneous behavior MUST NOT be replaced by mathematical-integer semantics merely to make a proof succeed.

**[TCB-ARITH-003]** If a C++ operation is partial because some executions have undefined behavior, verification MUST establish the definedness precondition before using a total formal operation to model that execution.

**[TCB-ARITH-004]** Integer promotions and usual arithmetic conversions MUST be modeled according to the selected C++ semantics.

**[TCB-ARITH-005]** Floating-point reasoning MUST account for the floating representation and operations promised by `SPEC.md`; mathematical real arithmetic MUST NOT silently replace IEEE/C++ floating semantics.

**[TCB-ARITH-006]** A three-way comparison of integers, `bool` values, enumerations or modeled floating values, whose result is tested against literal 0 where it stands, is lowered by the Clang bridge to the comparison of its two operands as Clang converted them (`clang/src/three_way.cpp`): `(a <=> b) R 0` and `std::is_*(a <=> b)` to `a R b`, and `0 R (a <=> b)` to `b R a`. The correspondence rests on C++ [expr.spaceship] and [cmp.categories]: a built-in `<=>` of integral operands after the usual arithmetic conversions yields `less`, `equal` or `greater` exactly as `<` and `==` of those operands decide, one of floating operands yields `unordered` besides where an operand is a NaN, for which of the tests only `!= 0` holds, as of the operands' own comparisons only `!=` does, and an ordering's comparison with literal 0, and each named test, holds exactly for the categories the standard lists. The bridge trusts that the standard library implements those categories as specified, and recognizes them only by their names in namespace `std`: the comparison operator or named test is a function the library declares, the ordering is `std::strong_ordering`, `std::weak_ordering` or `std::partial_ordering`, reached from the built-in `<=>` only through the conversions to a weaker category the library declares, and the other side is an integer literal 0 under the library's literal-zero type. Anything else -- an ordering a class's `operator<=>` produces, one stored, passed or returned, two orderings compared, pointer operands, or floating ones the target does not model -- is refused by name, and a `<=>` not tested where it stands is refused. Regressions: `e2e_three_way`, `negative_three_way`, `e2e_floating_forms`, the CONSTRUCT-044 row of `e2e_safety_subset`; mutation entries `three-way-zero-first-swap`, `three-way-relation-table`, `three-way-named-table`, `three-way-literal-zero`, `three-way-orderings-pair` and `three-way-operand-integral`.

**[TCB-ARITH-007]** Floating-point code MUST be verified only on a target established, for the options the program is compiled with, to have `float` and `double` as IEC 559 binary32 and binary64, evaluated with no excess precision and no contraction, under no option or pragma that relaxes IEEE 754 semantics (`SPEC.md` FLOAT-004, ARITH-014). Where that cannot be established, the translation unit's floating-point code MUST be refused.

The floating-point option check includes Clang's `-cl-` family on the command line and in driver configuration files. Clang can apply these OpenCL options to C++ expressions without defining `__FAST_MATH__`. Disabling contraction alone does not prevent reassociation.

**[TCB-ARITH-008]** A floating-point literal MUST be given the value the native compiler gives it, read exactly as the encoding of that value with no host floating-point arithmetic. The kernel checks that the encoding is canonical, not that it is the compiler's value.

**[TCB-ARITH-009]** The default floating-point environment at each verified operation (rounding to nearest, subnormals neither flushed nor read as zero, no exception trapping) MUST be reported as an assumption beside every claim that rests on a floating-point operation, and MUST NOT enter the proof kernel as a fact. A verified body that accesses or changes the floating-point environment MUST be refused (`SPEC.md` FLOAT-004).

**[TCB-ARITH-010]** Each floating-point operation a path evaluates MUST owe the conditions under which C++ leaves it undefined, read as the standard's text states them (`SPEC.md` FLOAT-003), and those obligations MUST NOT be discharged by the IEEE 754 value the total primitive gives.

**[TCB-UB-001]** Undefined behavior MUST NOT be used as a proof principle.

**[TCB-UB-002]** The absence of an observed runtime failure does not establish defined behavior.

**[TCB-UB-003]** A verifier may reject semantics it cannot model, but MUST NOT silently assume the undefined-behavior precondition.

**[TCB-UB-004]** Where a contract is partial because of a loop, the program built MUST NOT use the assumption of C++ that the loop ends ([intro.progress], `SPEC.md` CORRECT-007). Clang and LLVM are trusted to honor `-fno-finite-loops` in that compile; a compile of the erased text by any other means is outside the claim.

**[TCB-UB-005]** What the native compiler assumes of a function from its symbol MUST NOT reach a claim: a definition in a unit with C++L, and a contract, under a symbol it takes for a library's or for its own are refused (`SPEC.md` DECLCOVER-031). The table of these symbols (`clang/src/library_symbols.cpp`) is correspondence TCB. It holds the names of LLVM's `TargetLibraryInfo` and `RuntimeLibcalls`, of Clang's library builtins and of the C library, and every name reserved to the implementation; `unit_library_symbols_test` compares it with those tables of the LLVM the analysis links, which is of the release that compiles the program (ARCH-CLANG-004), so that a release which knows another name fails that test. Trusted beside it: that the compiler calls nothing of another name by itself; a symbol that an `asm` declaration at namespace scope defines; and what other translation units without C++L, libraries and the loader put under these symbols, an `operator new` of the program's own among them.

In this implementation (RFC 0019) the precondition TCB-ARITH-003 names is an
obligation of its own. A signed `+`, `-`, `*` or unary `-` is stated with the
wrapping primitive and owes `add_fits`, `sub_fits` or `mul_fits` of its operands;
`/` and `%` are stated with `quot` and `rem`, total by definition, and owe a
nonzero divisor and, signed, that the operands are not the least value and `-1`;
a conversion is stated with `convert` and owes, for a signed target, that the
value fits. `bool` is the core's one-bit unsigned type, so its conversion to an
integer type is `convert` of 0 or 1, which no target lacks room for; a
conversion to `bool` is never stated with `convert`, but as the comparison
`x != 0` C++ defines it to be (`boolean_conversion` in `clang/src/conversions.cpp`,
`negative_boolean_conversions`). An enumeration is stated as the integer type
of its values ([dcl.enum]/8): one whose underlying type is fixed as that type,
an unscoped one without a fixed type as the narrowest integer type holding its
enumerators, signed where one is negative (`unfixed_values` in
`clang/src/enumerations.cpp`, called from `clang/src/types.cpp`). A cast of an
integer to one of the second kind is stated with `convert` to that type and
marked (`Conversion::enumerated`), and owes, signed or unsigned, that the value
fits, since C++ leaves the cast of any other value undefined
([expr.static.cast]/10; `Definedness::Enumeration`); its value converts to an
integer type or `bool` as any integer does. The correspondence code is trusted
for two readings of libclang: the enumerators' values, and whether the
underlying type is fixed, which libclang does not expose and the bridge reads
from the declaration Clang prints, where ` : T` follows the name exactly when
it is fixed (`fixed_underlying_type`). A printed declaration of any other shape
is read as the whole underlying type, which asks more of a read and never less,
and a cast to it is refused, as is a cast to an enumeration whose enumerators
are all 0 (`e2e_unscoped_enumerations`, `negative_unscoped_enumerations`;
mutation entries `unscoped-enumeration-*`). The wrapping primitive is modular for every operand, so a valid
signed operation such as `-1 + -1` still reduces at the level of the encoding;
what the verifier relies on is that, once the obligation is discharged, the
kernel's linear rule proves the primitive's value, read as a signed value, equal
to the exact C++ result. The obligation is proven from what the path
established before the evaluation, never from the result, a later guard or the
postcondition, and no modular identity stands in for it. The primitives are logical TCB: their
typing, their folding on literals and the constraints linear arithmetic states
for them (`kernel/src/context.cpp`, `kernel/src/arithmetic.cpp`,
`kernel/src/term.cpp`, `kernel/include/cppl/kernel/linear_builder.hpp`).
They add no rule, axiom or assumption; each constraint is satisfied by every
machine assignment (proven for a model of the translation, `lin_sound_model`
in `formal/rocq/Linear.v`; the C++ corresponds to it by transcription, 41),
and where a primitive's definition is not linear nothing is stated, except
that a product of two unknowns is decided where the ranges its operands always
lie in, their types' or the narrower types a widening conversion took them
from, keep every product within the type.

Which operation owes which condition, and where, is correspondence TCB
(`compiler/obligations/src/definedness.cpp`, `compiler/obligations/src/contracts_evaluation.cpp`):
every operation a runtime path evaluates owes its condition under what the path
supposes before it, supposing only the postconditions of calls sequenced before
it, and a specification states the conditions of its operations as part of
what it states. The conversions C++ performs are read from the ones Clang
recorded (TCB-ARITH-004) and are never derived again: each operation is stated
at the common type Clang gave it after the integral promotions and the usual
arithmetic conversions, and an operand not already of that type is refused.
Types whose promotion is not modeled (`char8_t`, `char16_t`, `char32_t`,
`wchar_t`) fail closed where they are named. A bit-field promotes by its width
as Clang records it, from its storage widened to its declared type, and an
update computed in its promoted type is refused (`TCB-AGGREGATE-005`). libclang does
not expose the type an update `x op= e`, `++x` or `--x` computes in. For a `bool` and
each integer type of lower rank than `int` the bridge derives it (`SPEC.md` ARITH-013;
`clang/src/writes.cpp`): from the `int` or `unsigned int` Clang gives the right operand,
or, where there is none, from the width of `int` the Clang driver predefines for the
unit's own arguments (`__INT_WIDTH__`, `int_width_of` in
`compiler/driver/src/target.cpp`; TCB-CLANG-006), and the update is refused where that
is missing. That derivation is correspondence code. The refutation search,
which proposes the certificates, stays untrusted (§6).

Floats (RFC 0030, `cppl-core-0.13.0`). `float` and `double` are the core's
binary32 and binary64 only where the driver establishes TCB-ARITH-007 for the
options the unit is compiled with (`compiler/driver/src/floating_target.cpp`):
Clang's predefined macros state both formats' radix, sizes, precisions and
exponent ranges, infinities, NaNs and subnormals, `__FINITE_MATH_ONLY__ 0`, no
`__FAST_MATH__` and, on x86, SSE and SSE2 math; a preprocessor probe gives
`__FLT_EVAL_METHOD__` 0; the options turn contraction off by name
(`-ffp-contract=off` or `-ffp-model=strict`, the last one written deciding),
since Clang contracts by default in C++, and name no other option of the
floating-point family outside a list of those that only restore IEEE 754 or
bear on nothing modeled; `-Xclang`, `-mllvm` and `-Xarch` refuse; the options
of a configuration file the driver reads count as those of the command line, and
come before them, where every line of the file is blank, a comment or options
written as plain words, and any other file refuses; and the preprocessed unit,
its headers and `_Pragma`s included, has no
pragma that bears on floating-point evaluation (`STDC`, `float_control`,
`fenv_access`, `fp_contract`, `clang fp`, `GCC optimize`). Anything else leaves
every floating type unmodeled, with the reason named where one is used, so a
unit compiled with Clang's defaults is refused as before. `long double` and the
other floating types are never modeled. A literal is the value Clang evaluates
it to, taken as its encoding with integer operations only: a `double`'s bits as
they are, a `float`'s from the `double` Clang widens it to, refused where it is
not exact, and a written minus flips the sign bit (TCB-ARITH-008,
`clang/src/floating.cpp`). Each operation is the core primitive that denotes
it (`compiler/obligations/src/float_terms.cpp`): `!=` is the negation of `==`,
and `>` and `>=` are `<` and `<=` with their operands swapped, as C++ defines
them on IEC 559 values. Each owes FLOAT-003 where it is evaluated (TCB-ARITH-010,
`compiler/obligations/src/float_definedness.cpp`): a division owes
`feq(y, +0) = 0`, which no zero satisfies; `+`, `-`, `*`, `/`, unary `-` and a
narrowing conversion owe that their result is an infinity only where an operand
is one and a NaN only where an operand is one; a conversion to an integer type
owes a finite value strictly between the type's bounds, stated with literal
powers of two; a conversion from an integer of at most 64 bits, and a widening
one, owe nothing. A conversion to `bool` is `!=` with +0, true of a NaN, and owes
nothing (`floating_conversion`). An update computed in another type is that
operation between two such conversions, each owing its own condition
(`scalar_conversion` in `clang/src/conversions.cpp`, `lower_update` in
`clang/src/writes.cpp`). The core has no selection between floating values, so a
`?:` of them is read as two paths: the statement is lowered once for each arm
under that arm's condition, or the operation reading it is taken on each arm,
and each arm owes only what it evaluates (`clang/src/floating.cpp`).
For a floating ghost, the bridge checks the entire initializer for effects
before routing each declarator through the same selection logic as a runtime
statement (`ghost.cpp`, `statements.cpp`, `selections.cpp`). It binds the
selected value on each path before checking subsequent declarators. Dropping
an arm could hide undefined behavior or a false invariant. This extends
the cases handled by the trusted bridge under TCB-ERASE-005, with no new
kernel rule, axiom or assumption (`float-ghost-selection`,
`float-selection-other-arm`, `negative_floating_selections`).
A named constant is the value Clang evaluates it to
(`named_constant`), read only where its declaration is `const`, not `volatile`, and
its initializer is declared `constexpr` or is a literal; Clang folds an overflow or
an invalid operation where C++ leaves it undefined, so a constant with such a
result, or with a literal outside its type's range, is refused. On literal operands the kernel's evaluation decides each. On
anything else an obligation is proven only by a row of the float lemma table,
instantiated by `compiler/automation/src/float_rows.cpp`, which reads the
table from the kernel, and checked by the kernel like any evidence. Literal
bounds in scope bound an operation on unknowns through the 59 rows of
`cppl-core-0.13.0`, instantiated by `compiler/automation/src/float_bounds.cpp`:
each operand's bounds bound the operation's value by its monotonicity rows,
chained by the order rows, finiteness follows between finite bounds, and a
product of factors of either sign is taken by cases on one's sign, by
`fle_total`. A comparison of unknowns follows the orders premises state from one
operand to the other (`compiler/automation/src/float_order.cpp`), and no order is
read from a comparison that fails. Every step is a row instance the kernel checks, so an obligation
whose bounds admit an undefined evaluation stays unproven and the code is
refused. The default environment (TCB-ARITH-009) is reported beside
every claim whose contract or body states a floating value, beside every claim
that makes a verified call to one, and beside every claim resting on an
imported contract recorded with it, in the text and JSON trust reports and in
the verification interface, where it travels as the model `default
floating-point environment`; no such claim is assumption-free, and the
environment never enters the kernel. A verified body that calls into `<cfenv>`
or `<cmath>` is refused as any call to a function not declared pure is. The
target probe, the literal reading, the lowering, the obligations and the report
are correspondence TCB (41); the row and bound searches are untrusted (6).

---

# 18. Equality, logical connectives and quantifiers

Formal equality and logical connectives are checked by the logical TCB, while their correspondence to source specification syntax is handled by the correspondence TCB.

**[TCB-LOGIC-001]** The recognizer/elaborator MUST distinguish formal `Eq<T>(a,b)` from ordinary C++ names according to `SPEC.md`.

**[TCB-LOGIC-002]** `&&`, `||`, implication and equivalence in specification context MUST lower according to their formal semantics and precedence, not according to an approximate textual parser.

**[TCB-LOGIC-003]** C++ short-circuit behavior relevant to definedness of lifted operands MUST be represented exactly where `SPEC.md` requires C++ evaluation semantics.

In this implementation a condition a path is taken on, an `if`'s or a loop's, is split into the routes its `&&`, `||` and `!` select (`lower_condition` in `clang/src/control.cpp`), and what a route's leaf reads through a subscript or a pointer is formed, owing its bound or capability, on that route alone. A value a body computes with `&&` or `||` is written as the conditional C++ evaluates, `a ? b : false` and `a ? true : b` (`runtime_value` in `clang/src/statements.cpp`), so the second operand is an arm whose operations owe their conditions under the first operand's outcome, as an arm of `?:` does; a returned `?:`, `&&` or `||` is a return on each route its condition selects (`selected_value`, and `lower_returned` in `clang/src/selections.cpp`), and a declaration of one local or an assignment computing one whose arm reads through a subscript or a pointer is lowered once on each such route, that route's arm evaluated in place of the selection (`selected_reading`, `ChosenArm`, `lower_selected_statement`). So is a statement -- a declaration, an assignment, a compound assignment, a call, a return of a value that is not itself a selection -- holding such a selection anywhere C++ evaluates it whatever an unchosen selection does: as an operand, a call's argument or a member's initializer, or inside an arm its route chose, one selection after another in the order C++ evaluates them (`first_reading` in `clang/src/statements.cpp`). On a route the selection is read as its arm, both where the value is built (`build_expression`, through `Signature::chosen`) and where the places it reads are formed (`materialize_derefs`), so what the other arm reads is formed nowhere on that route. Splitting a statement on a condition before the rest of it is evaluated keeps its meaning because within one statement only its outermost call may write, so every condition reads the state C++ reads it in, and a condition is a pure value whose own reads owe their conditions on its routes. Where a clause states a proposition, `&&` and `||` stay the connectives a specification states; as a value of a pure function's definition or of a term, each is the same conditional (`TermLowering` in `compiler/obligations/src/generate.cpp`). In a term, beneath `!` or compared as a value, its second operand owes its conditions where the first selects it, as an arm of `?:` does (`collect` in `compiler/obligations/src/definedness.cpp`, ARITH-010), and a pure function's definition evaluating such an operation anywhere is refused (`first_definedness_site`, ARITH-011). A loop invariant stating an implication, an equivalence, a conjunction or a disjunction is projected as a contract clause's formula is, its form recorded (`invariant_formula` in `compiler/frontend/src/projection_paths.cpp`), read from that form with each C++ leaf at the loop head's versions (`build_invariant` in `clang/src/formal.cpp`), and lowered as a clause's connective is (`specified` in `compiler/obligations/src/specification_connectives.cpp`): a premise states its own definedness, and the conclusion's is owed where the premise holds; the one proposition is both owed at entry and preservation and supposed at the head. A parenthesized operand of a proposition's `&&` or `||` is read as a proposition of its own, and a parenthesized pointer member access as the C++ it is (`member_access` in `compiler/frontend/src/formal_projection.cpp`, GRAMMAR.md 29). TCB delta: none in the kernel, no axiom and no assumption; the correspondence code named here. Pinned by `e2e_conditions`, `negative_conditions` and the `logical-value-*`, `condition-leaf-*`, `returned-arm-*`, `statement-arm-*`, `nested-arm-*`, `invariant-*` and `parenthesized-*` mutation entries.

A comma in a specification evaluates both operands (EXPR-020,
SPECEXPR-002, ARITH-010). The Clang bridge binds the discarded value
before the result. The definedness walk in `definedness.cpp` visits both
the initializer and the body of a `PlaceVersion` inside a value. Skipping
the binding allowed `(1u / x, x) == x` to be proved for every unsigned
`x`, including zero. The guarded Law, its refused twin and the contract
regressions in `term_short_circuits.sh` distinguish this case from
ordinary reads of an already checked version. The kernel rules and
trusted assumptions are unchanged.

A proposition that is itself a comma expression is refused by the bridge
(`clang/src/stated_commas.cpp`, SPECEXPR-009). The function the projector
writes for `ensures (P, Q)` returns `Q`, so a proof of it would be a proof
of less than the text shows. The bridge reads the expression that function
returns, through the shape of its formal syntax, and refuses the operator at
its place in the source. TCB delta: none in the kernel, no axiom and no
assumption. Pinned by `negative_comma_propositions` and the
`comma-proposition-*` mutation entries.

A `!` before a formal equality, a quantifier, an implication or a connective of them is projected by rewriting (`negation` in `compiler/frontend/src/formal_projection.cpp`; `SPEC.md` 7.8): `!(P || Q)` as `!P && !Q`, `!(P && Q)` as `P ==> !Q`, `!(exists (T x) { P })` as `forall (T x) { !P }`, and every other `!P` as `P ==> false`. That rewriting is correspondence code and trusted; what it states is proven and used by the kernel's existing rules. Each form is constructively the negation it stands for. A proposition stating a memory capability or a resource is refused under `!` (MEM-028), since those are no propositions of the kernel. A premise refuted by the others is used by untrusted search (`compiler/automation/src/refuted_premises.cpp`), whose evidence the kernel checks. TCB delta: none in the kernel, no axiom and no assumption. Pinned by `e2e_negated_propositions` and the `negated-*` mutation entries.

A specified operand is lowered to what it states, what it requires and its truth where its requirement holds (`Specification` in `compiler/obligations/src/definedness.hpp`): what it states holds exactly where the other two both do, and with nothing required its truth is what it states, so a specification owing nothing is stated as before. A connective restates its first operand's truth wherever it restates that operand, as the premise of what the second operand owes and beside the second's statement, and owes the first operand's requirement once beside it (`combine` in `compiler/obligations/src/specification_connectives.cpp`). Each form it builds is equivalent to the one that restated the whole operand, because the operand's truth and its statement agree wherever its requirement holds, so every operand still owes its definedness exactly where C++ evaluates it (SPECEXPR-002, ARITH-010, BOUNDARYEX-001), and a chain states each requirement once instead of once for every connective above it. An existential's truth is its statement, since a value defining its body need not be one satisfying it. A connective that would state more than `kMaxSpecificationNodes` (2^20) nodes, counting its propositions and their terms, is refused as unsupported semantics before it is built, and nothing is assumed in its place. TCB delta: none in the kernel, no axiom and no assumption; the correspondence code named here. Pinned by `e2e_specification_chains`, `negative_specification_chains`, `negative_specification_disjunct_definedness` and the `specification-node-bound`, `connective-selected-definedness`, `disjunct-stated-right-definedness`, `disjunct-left-definedness` and `premise-definedness` mutation entries.

An indexed refinement with a symbolic index (`SPEC.md` DEP-006, DEP-007) is correspondence code as well. The bridge resolves the family, its carrier and each index in the scope before the binder, and the obligation layer substitutes the indices in the family's predicate with the kernel's capture-avoiding substitution and states the membership. An index read from a mutable value, resolved in the wrong scope or converted without a proof would state membership in another type, so each is refused; in the signature of a verified function only a `const` by-value parameter before the one it types is an index, never a member function's object (`clang/src/formal.cpp`, `negative_dependent_signatures`). Each membership a signature states is resolved by Clang in a declaration that holds the parameters before the binder alone and names the bound value with a generated name, so C++'s own lookup decides what an index names, and the family is the nearest one declared in the scopes that hold the signature (`compiler/frontend/src/namespaces.cpp`); both are correspondence. The independent coverage pass restates each membership from the typed program (`compiler/obligations/src/coverage_propositions.hpp`, `coverage_scalar_lowering.hpp`). The kernel sees only the resulting proposition.

**[TCB-LOGIC-004]** Universal/existential binder scope and substitution MUST be capture-safe.

**[TCB-LOGIC-005]** `assume` MUST name context-supplied evidence only; it MUST NOT create a new proposition.

**[TCB-LOGIC-006]** `exact`, `apply`, `rewrite`, `cases`, `decompose`, `induction` and automation MUST ultimately produce evidence checked against the intended goal or invoke another explicitly trusted checker defined by this trust model.

The range of a binder is correspondence TCB. The kernel quantifies over core types, which carry no refinement, so a binder or a parameter of a refinement type is stated with that refinement's membership as a premise (`SPEC.md` FORALL-001), and whether every such binder is so stated is not something the kernel can see. The bridge recovers the refinement from the binder's written type and obligation construction states it (36.3).

---

# 19. Case analysis, decomposition and representation models

Structural proof features can be logically sound while still depending on a representation correspondence that is wrong. This correspondence is TCB.

**[TCB-DECOMP-001]** A representation model/provider that defines the state partition of a C++ type is part of the correspondence TCB unless an independent checker derives the partition from authoritative semantics.

**[TCB-DECOMP-002]** A provider defect that omits, merges, invents, or mischaracterizes a C++ state can be a soundness defect when generated case assumptions no longer correspond to runtime states. It MUST NOT be claimed that a bad provider can only cause incompleteness.

**[TCB-DECOMP-003]** Exhaustiveness MUST cover every state required by `SPEC.md`, including residual states such as unnamed enumeration values and `std::variant` valueless state where applicable.

**[TCB-DECOMP-004]** Payload bindings MUST denote the actual logical subobject/observation represented by the arm; they MUST NOT be invented values.

**[TCB-DECOMP-005]** Pointer case decomposition MUST establish only null/non-null state unless additional capability/lifetime facts are independently available.

**[TCB-DECOMP-006]** A product decomposition MUST be obtained from the resolved type rather than from whatever declaration cursors the C++ authority happens to expose, and MUST account for every part of the object, base subobjects included. A route that reports no members for an instantiated class template, or no base for a derived one, does not report an empty object: it reports nothing, and a decomposition built from it would identify values that differ in the part left out (`TCB-DECOMP-002`).

A case omission, `omit label by contradiction evidence;` (`SPEC.md` `CASE-004`,
`CASE-011`), adds nothing to this TCB. The named evidence and the standing
premises, including the case discriminator, must yield `False` by the checked
refutation above (§6). This also applies to the residual discriminator the
engine derives. The kernel checks the omission as a separate obligation.
Falsity elimination (§5.1) then closes the enclosing goal. This uses existing
kernel rules and adds no axiom or assumption. What an
omission rests on is what an arm rests on: that the provider's discriminator for
the omitted case is the right one (TCB-DECOMP-002). A discriminator that stated
the wrong condition could make a possible state look contradictory, exactly as
it could hand an arm a false premise. Omission therefore adds no correspondence
of its own, and a provider defect is as much a soundness defect for it as for an
arm.

**[TCB-DECOMP-007]** A case split on a runtime path (`SPEC.md` 20.7) adds no kernel rule, axiom or assumption, but it is a verification-condition split, and the decision to split lies in the correspondence layer the same way a conditional's does (§12.1). Each arm's conditions MUST suppose exactly the proof-side split's facts for that case, and every state of the partition MUST have exactly one arm walked; a state with no arm would drop its path from verification without any kernel ever seeing it. The path walk re-checks that coverage itself rather than trusting the split it was given. The subject MUST be read through the one storage read, so a case fact names the version current where the split stands and never a later one. TCB delta: the split's path walk (`compiler/obligations/src/contracts_conditions.cpp` `split_path`) and its lowering (`clang/src/bridge.cpp` `lower_split`).

## 19.1 Standard representation obligations

For each modeled standard representation, the correspondence TCB must correctly identify semantic identity and public state space. At minimum:

```text
scoped enum
    every underlying-domain value, named distinct values, unnamed residual;
    each enumerator's value read at the underlying type's width and signedness,
    so an unsigned enumerator with its top bit set is never taken as negative

std::variant
    one state per alternative index plus valueless state

std::optional
    some / none

std::expected
    value / error

pointer
    null / non_null only

product decomposition
    existing component subobjects in specified order; no invented alternative states
```

Recognition by spelling alone is insufficient where aliases, namespaces, templates or substitution can change semantic identity.

---

# 20. Induction and termination trust

**[TCB-TERM-001]** A proof computation whose soundness relies on termination MUST not be admitted through an unchecked recursive evaluator.

**[TCB-TERM-002]** Termination measures MUST be interpreted under the well-founded ordering specified by `FOUNDATIONS.md`/`SPEC.md`.

**[TCB-TERM-003]** Recursive call decreases obligations MUST cover every recursive edge in the relevant strongly connected recursion set.

**[TCB-TERM-004]** Lexicographic measures MUST preserve component order and strictness as specified; dropping components or comparing in a different order is a trust defect.

**[TCB-INDUCT-001]** Induction principles are part of the formal calculus or correspondence model defined by the governing documents; their base cases, predecessor relation, range premises and induction hypotheses MUST be generated exactly.

**[TCB-TERM-005]** Comparing measures across an override MUST use the mapping of receiver and parameters TCB-DISPATCH-003 uses, and a recursion that a dispatched call closes MUST be admitted only where every override in the cycle is so compared (`SPEC.md` CLASS-021). Measures of different types are compared by exact value (TERMINATION-008); a comparison at either machine type would admit a descent that wraps.

The shared tuple comparison uses strict order at the first differing component.
Only an override may tie the interface on the last component after an equal
prefix. Every continuing iteration and recursive edge still owes strict descent.
Mixed components use exact integer embeddings after their own definedness and
membership obligations. The mutations `override-measure-last` and
`lexicographic-last-falls-strictly` distinguish the two judgments.

**[TCB-INDUCT-002]** `decreases` is not itself induction evidence and induction is not itself runtime termination evidence.

---

# 21. Objects, classes, construction and destruction

**[TCB-OBJ-001]** Construction reasoning MUST follow C++ initialization order, base/member lifetime rules and selected constructor semantics.

The constructor's measure is an entry observation (TERMINATION-008).
Elaboration checks every component for reads of the receiver's members
before initialization. The `constructor-measure-entry` mutation removes
this check. A zero descent count cannot justify an invalid entry read.

A derived object with no data members still has a lifetime. For a direct
binding to a const base reference the front end checks the Clang upcast,
the complete decomposition and the live declaration of the source. It
needs no field projections in this case. Default initialization through
this route requires effect-free base construction. A virtual call through
the reference still uses the checked base contract (TCB-CALL-007).

**[TCB-OBJ-002]** A refined member or base MUST satisfy its semantic validity obligation on every construction path that creates the corresponding live subobject.

**[TCB-OBJ-003]** Default member initializers, aggregate initialization, delegating constructors, copy/move operations and temporary materialization MUST NOT bypass refinement or lifetime obligations.

**[TCB-OBJ-004]** Destruction and lifetime end MUST invalidate capabilities and value facts that depend on the destroyed object.

**[TCB-OBJ-005]** `const` member functions and cv-qualification MUST follow C++ alias/mutation semantics; they MUST NOT create global immutability facts.

**[TCB-OBJ-006]** A verified member function's implicit object is a receiver place, and its modeled subobjects are places projected from it by the member and element numbering a member access resolves to (`SPEC.md` CLASS-008). This implementation lowers the receiver to one reference parameter per scalar place; the lowering is correspondence code in the Clang bridge, and it MUST preserve the object's identity and alias relations: an enumeration that skipped a place a body can reach, numbered a member as another, or passed the places of one object as unrelated storage would let a write escape the facts it must invalidate. A bit-field the model covers is a place of its storage type (`TCB-AGGREGATE-005`). A member whose storage is not modeled -- a reference member, a bit-field the model does not cover, a member of a union or of an anonymous struct, a volatile member, a pointer -- is left without a place and refused wherever a verified body names it, never read as some other member, and a class whose storage the model does not cover -- a union, a class with a base whose members it does not hold as its own (TCB-OBJ-013) -- is refused whole; a class holding its bases' members as its own has them as places of its own, numbered as `record_fields` lists them, a polymorphic class whose bases are nonvirtual has its bases' members among its places by their declarations, and a class whose bases hold no data members has its own members as its places, since its bases add none (`base_storage` in `clang/src/signature.cpp`). A member of a base named without an object in a member function, or through `this`, is the place of the object's class that member stands at (`base_positions`), the class being the innermost class definition or member function holding the access (`enclosing_object_class` in `clang/src/access.cpp`). A member array, built in or `std::array`, is one place per element, numbered as the subscript resolves (`collect_receiver_leaves` in `clang/src/signature.cpp`); how many elements a `std::array` member has is read from Clang's resolved template argument, never from which refinements are known, so a caller and the member function it calls enumerate the same places, and an element type written as a refinement of `std::array` refuses the member function where its refinements are read (`SPEC.md` STDMODEL-020, mutation entry `receiver-std-array-refined-element`).

**[TCB-OBJ-007]** The implicit object is caller storage. Its places relate to every other access path exactly as the common alias model relates them (`BodyLowering::may_alias`, `TCB-ALIAS-001`, `TCB-ALIAS-003`): every other external place, a dereference, a call's write and an unsafe block may reach them, and no type-based argument keeps them apart. Two scalar places of one object are disjoint because C++ never lets two scalar objects that are not bit-fields overlap (`SPEC.md` CLASS-010); adjacent bit-fields share a memory location, but each is still an object of its own whose value a store to its neighbour does not change ([intro.memory], [expr.ass]), and the shared location matters only to concurrent access, which a verified body does not perform (`SPEC.md` CONCUR-003), so a bit-field is a place apart from every other member too; that holds where either place's path selects an element at a term too, provided the two paths take different members or different constant elements at some step: whichever element the term selects lies inside the member its path names, so `this->items[i]` is never `this->size` (`Local::diverges_from` in `clang/src/places.hpp`). A step at a term decides nothing on its own, so an element at a term and a constant element of one array are never apart. No other disjointness is inferred for a subobject form, and the forms that may overlap are refused rather than modeled as apart. Pinned by `negative_member_storage` and the `member-disjoint-symbolic-target` and `member-disjoint-symbolic-other` mutation entries.

**[TCB-OBJ-008]** A call on an object passes the object's places as the callee's implicit-object arguments (`SPEC.md` CLASS-011, `TCB-ALIAS-005`). Every place the callee may write -- each place of its object when it is not `const`, a `mutable` member when it is, each argument its reference parameter may write -- receives a fresh post-call version, of which only the callee's established postcondition is supposed; so does every place it only reads that the common alias model does not keep apart from one it writes, and every place when it may write through a pointer. A place it only reads that no write of the call can reach keeps its version, and the callee's postcondition is supposed of it at that version. Which places those are is decided from the callee's declaration and the caller's own storage, including the read-only check on an inline definition in the class described under TCB-OPERATOR-001. A separately defined receiver gets no such exception (`ARCHITECTURE.md` ARCH-CALL-001). A receiver a pointer parameter designates is formed as dereference places under the capability the contract states for the pointer, `readable` for every place and `writable` as well for each the callee may write (`SPEC.md` VERIFIED-038).

**[TCB-OBJ-009]** A refined place a function receives by reference -- a place of its implicit object or a reference parameter -- is not charged its refinement at a normal return merely because the function returns (`SPEC.md` CLASS-010, REFINE-060 to REFINE-062). Its validity at return is derived from closed accounting kept by the Clang bridge: the version it entered with holds the refinement, a write charged the place's refinement establishes a valid version, a call's effect charged at the caller does, the version a place a loop may write has at the loop's head does, since entering the loop and every path that goes on to another iteration are charged the place's refinement (LOOP-008), and a write through another access path that may reach the place is charged the place's refinement too and leaves it valid exactly when it was valid before. Every other version -- one an unsafe block, a call writing another argument or any route not listed left -- is not derived valid, and the return is charged the refinement for it. This accounting replaces an obligation the kernel used to check at every return, so an error in it -- a route that establishes a version without charging it and is still counted as valid -- would let an invalid value reach a caller that supposes validity. That is why absence is the default: a version is valid only where one of the listed routes marked it (`TCB-REFINE-009`).

**[TCB-OBJ-010]** An aggregate initializer that gives fewer elements than its aggregate has members leaves the trailing members out, and C++ copy-initializes each from an empty initializer list ([dcl.init.aggr]): a scalar is its zero, `false` for `bool`, and an aggregate the same rule member by member. The Clang bridge records each scalar left out as a leaf whose first value is the zero of its type, bound at the leaf's declared type so a refined member owes its predicate of zero (`value_initialized` and `initial_value` in `clang/src/value_initialization.cpp`, `TCB-OBJ-003`). A default member initializer takes precedence. The aggregate walk accepts modeled constants and refuses unsupported initialization and unmodeled constructors. For a bit-field, libclang exposes the width as an expression child. The bridge isolates the initializer by printing the resolved field with and without initializers using `CXPrintingPolicy_SuppressInitializers`. It relies on Clang to preserve the initializer and its literal value in that suffix. Ambiguous printings, nonliteral expressions and literals outside the intersection of the declared and stored ranges are refused. Constructors use the same check. This extends trusted source correspondence without adding a rule or an assumption. A list whose elements name their members (`.m = v`) is matched to members by the field each designator resolves to, not by position, and each member it names none of is left out under the same rule (`designated_leaves`); a designator C++ does not have and Clang accepts -- members named out of declaration order or twice, a member of a member, an array element, a list mixing named and positional elements -- is refused by name, since the order C++ evaluates and initializes such a list in is not the one modeled. A scalar member given a braced list takes its one element, or its zero where the list is empty (`build_expression` in `clang/src/expressions.cpp`). An element that is neither a braced list nor a value of a class, given for a member that is itself an aggregate, begins that member's own members with its braces left out, and they take as many of the elements that follow as they are, as C++ matches them ([dcl.init.aggr]); every member no element reaches is left out under the rule above (`positional_leaves` in `clang/src/value_initialization.cpp`). Braces left out of a member whose class declares a constructor, which C++ would run on the element instead, or has a base, whose own braces would be left out too, are refused by name. A local with no initializer is default-initialized, never value-initialized, and stays refused. A local of a class declaring no constructor initialized by `T x{}` where the class is no aggregate -- one with a virtual base -- or by `T x = T()` is value-initialized: zero-initialized, then default-initialized by the constructor C++ declares, which gives each member its default member initializer; that is what leaving out every member gives, and it is lowered so (`implicitly_value_initializes` and `value_initialized` in `clang/src/value_initialization.cpp`). A base an aggregate initializer gives no element is value-initialized the same way, its members at the derived class's positions (`collect_leaves`). A value-initialized bit-field without a default starts at the zero of its storage, and an unnamed bit-field, which is not a member ([class.bit]), is not one of the members counted (`TCB-AGGREGATE-005`). Regressions: `e2e_member_storage`, `negative_member_storage`, `negative_bit_fields`; `e2e_braced_values`, `negative_braced_values`; `e2e_brace_elision`, `negative_brace_elision`; `e2e_multiple_inheritance`, `negative_multiple_inheritance`; mutation entries `brace-elision-direct`, `brace-elision-left-out`, `brace-elision-constructor-refused`, `value-init-zero`, `value-init-default-member-initializer`, `value-init-constructor`, `value-init-designated`, `value-init-scalar-braces`, `designated-declaration-order`, `designated-by-name`, `designated-left-out-until`, `designated-element-effects`, `braced-scalar-zero`, `braced-empty-local`, `value-initialized-implicitly`, `value-initialized-zero`, `base-decomposed-left-out` and `bit-field-default-initializer` and `bit-field-default-range`.

**[TCB-OBJ-011]** A verified constructor is lowered by the Clang bridge as the initialization C++ runs ([class.base.init]): the object's places enter with no value and a `DEFINEDBEHAVIOR-010` flag false; each data member, in declaration order, is written from its mem-initializer when one names it -- `m{}` and `m()` as the zero of its type, and a member of class or array type from a braced list of its members leaf by leaf as a local of its type is, one the list leaves out from its default member initializer or else its zero (`collect_leaves` in `clang/src/declarations.cpp`), a member of class type also from a whole value evaluated once (`lower_member_initialization`, `TCB-AGGREGATE-001`) -- else from a default member initializer that is a constant of its type, else not at all; then the body runs (`plan_construction` and `lower_construction` in `clang/src/constructions.cpp`, `extract_body` in `clang/src/lowering.cpp`). Reading the mem-initializers from Clang's resolved cursors in field order, never in the order they are written, is the correspondence; reading them in written order would let a member initialized later be read as if it held its value. What the construction initializes is its summary: every member a mem-initializer or a default member initializer gives a value, and every member the body may write, decided syntactically from the definition, so a member the body never names is outside it. The constructor owes each member of the summary assigned on every path by which it returns, as a definedness obligation the kernel checks (`completed`), and a refined member outside it is charged its predicate there, which fails; its postcondition may read no member outside it, and no member under `old(...)`, since none holds a value on the constructor's entry (`elaborate_contracts.cpp`). A construction in a verified body is a call whose implicit object is the new object's places (`lower_constructed` in `clang/src/constructed_objects.cpp`). A temporary, `T(a)` or `T{a}`, and one an argument is converted to, is such an object with no name, whose places stand where the expression stands (`lower_temporary`); one whose destruction runs a destructor of the program's is refused. In each: its arguments are evaluated before the object's lifetime begins, while C++ already puts the object in scope, so an argument naming the object is refused, a read of a member and a member call alike, and the arguments are lowered over the places in scope before the declaration, none of the object's among them ([basic.life]); the caller owes the precondition and supposes the postcondition, each member of the summary leaves assigned, and every other leaves with a flag false, so the summary, recomputed from the same definition at the call, decides only what the caller may read, and a summary that claimed more than the constructor assigns would be refused at the constructor's own return. A constructor with no definition in the unit initializes nothing a caller may suppose. An object a reference parameter of the constructor designates holds a value on entry, as every parameter does, while no member of the object constructed does and C++ lets no caller name one before the constructor begins ([class.cdtor]), so the two are kept apart (`designates_apart` in `clang/src/constructors.cpp`); one of a type of one byte, and one whose object may hold an object of the class constructed, is not, and a constructor whose unsafe code may write through a reference to const is refused where it is called. An exception leaving a constructor's body ends the construction: C++ destroys the members and bases it constructed, the last one first, or, after a target it delegated to returned, the whole object ([except.ctor]), so each `throw`, rethrow and site that may throw in the body runs the verified destructors of that plan, each owed its precondition at what its object holds there, before the exception leaves (`plan_unwinding`, `unwind`), and the postcondition is owed on normal returns only. No object of it exists for the caller, whose exceptional continuation is lowered from the places in scope before the declaration. The initialization plan includes implicit default constructors. Each mem-initializer runs its effects and temporary construction in declaration order. The bridge checks access to unconstructed members, including access through a call (`unconstructed_members.cpp`). An exceptional exit unwinds just the completed bases, members and elements before any function-try-block handler. A partial construction with no supported cleanup plan is refused. A call to a modeled library function is classified as every call is (§23): a path continues only on its normal return, and a construction that ends by an exception leaves no object a caller continues with. A base holding data whose members the class holds as its own (TCB-OBJ-013) is default-initialized, as C++ initializes a base no mem-initializer names: each of its members is one of the object's places, which its default member initializer, a constant, initializes or which stays indeterminate. A default member initializer of a scalar member of the class itself that is not a constant is evaluated in declaration order, over the members initialized before it. A direct base with an exact receiver embedding and a resolved initialization order may be named by a mem-initializer (for virtual bases see TCB-OBJ-015): a braced list for an aggregate, value-initialization of a class without a provided constructor, or a verified constructor defined in the unit. A verified constructor selected by a direct member initializer runs on that member's storage, with the matching field prepended to each receiver path. A provided empty base still has a call in direct base order even though it has no receiver leaves. Each of these constructors, including a delegation target, is called on the places of the object its receiver corresponds to, matched by declaration (`SPEC.md` CLASS-019): the caller owes its precondition, supposes its postcondition and takes as initialized exactly the places its summary owes at every return, so a match of another place, or a summary that claimed a place the target only may write, would let an indeterminate member be read. The arguments are evaluated before any place of the object holds a value and are refused if they read it, call a function, read a global or have an effect, a default argument being read as the called constructor's declaration states it, and a delegation chain is bounded at 32. An inherited constructor, a base that is virtual or polymorphic, a base whose provided constructor no mem-initializer names, a member requiring an unresolved implicit constructor, a member of untracked type, a mem-initializer of an array member other than a braced list of its elements or value-initialization, a parameter through which the constructor could write caller storage outside the checked move in `TCB-AGGREGATE-002`, an unmodeled copy or move constructor, and in an abstract class a member call on the object under construction and a use of `this` as a value, which may reach a pure virtual function ([class.abstract]), are refused by name (`clang/src/constructors.cpp`, `clang/src/constructions.cpp`). Regressions: `e2e_constructors`, `negative_constructors`, the constructor constructs of `e2e_safety_subset` and `e2e_erasure_equivalence`; mutation entries `constructor-empty-base-call`, `constructor-member-ready`, `constructor-declaration-order`, `constructor-summary-owed`, `constructor-caller-flags`, `constructor-precondition-member`, `constructor-postcondition-indeterminate`, `constructor-entry-member`, `constructor-entry-unrefined`, `constructor-exception-destroys`, `constructor-initializer-unwinds`, `constructor-noexcept-initializer`, `constructor-abstract-call`, `constructor-abstract-this`, `constructor-self-reference`, `constructor-member-list-left-out`, `constructor-member-copy`, `constructor-parameter-writes`, `constructor-parameter-byte` and `constructor-parameter-unsafe`.

**[TCB-OBJ-012]** A verified destructor is run by the Clang bridge where C++ ends the lifetime of a local of its class ([class.dtor], [stmt.jump], [stmt.return]): a local declared in a block or in an `if` or `for` initializer is scheduled for its destructor when the class provides one the unit marks verified (`scheduled_destructor` and `schedule_destruction` in `clang/src/destructions.cpp`), and each transition the lowering makes to what follows -- the end of a block, `return`, `break`, `continue` and a forward `goto` -- runs the destructor of every local alive on that path whose block the transition leaves, decided from the chain of statement lists the target continues through (`open_scopes`, `leave_scopes`), the latest declared first; a `return` computes its value before any of them (`returning`). For an `if` or `for` declaration the chain retains its scope through the branches, condition declarations, loop body and increment. The bridge records exposed calls in the condition and increment with that local alive. This extends the correspondence in `control.cpp` and `loops.cpp` without changing the kernel, axioms or assumptions. That chain is the correspondence: a transition that left a block without passing through it, or an order other than reverse declaration, would let a destruction be missed or reordered. Each run is a call (`destroy_each`): the caller owes the destructor's precondition at the values the object's members hold there, hands it each member as a read that owes the member's `DEFINEDBEHAVIOR-010` flag, supposes its postcondition, and marks the object destroyed, so no later transition runs it again. The destructor's postcondition reads a member only under `old(...)`, since the member's lifetime has ended where it returns (`elaborate_contracts.cpp`); a destructor that may end by an exception is refused, since it is declared not to throw. A class whose members, array elements or bases have destructors that run code is destroyed by a sequence planned from Clang's declarations before any of it is lowered (`SPEC.md` CLASS-020, `clang/src/destructions.cpp`): the class's own destructor, its members in reverse declaration order, its nonvirtual bases in reverse declaration order and, for the complete object, each virtual base once in reverse of its initialization, with the elements of an array from the last. Each step is a call that owes its precondition, and the storage it ended is marked destroyed. The contract of a destructor covers its own implicit steps. The order, the single destruction of a shared base and the completeness of the list are the correspondence; a step that cannot be modeled refuses the whole object. A virtual destructor is the one the class of each destroyed object names, since each is complete or the base subobject a class holds, so nothing is dispatched; it is checked against each it overrides, found past the destructors C++ generates (`overridden_destructors` in `clang/src/dispatch.cpp`, TCB-DISPATCH-003), and a `delete`, which may dispatch, is refused. What the model does not follow is refused by name: a deleted or unverified destructor, one whose unsafe code may write, a destruction with effects of a library class, a union or a template specialization, and a provided intermediate destructor whose virtual cleanup runs program code or whose shared leaves overlap another destruction step; a condition variable requiring destruction or an initializer of a `switch` whose children omit it; a static local, a temporary, a local copied from another and an explicit destructor call, each still refused as an unmodeled type or call; and any site that may end by an exception then and that no exceptional continuation covers (`expose_calls`, `first_unshown_exposed` in `compiler/elaboration/src/throwing.cpp`). A `throw`, and a site of an expression statement, a declaration, a `return`, an unsafe block or the condition of an `if`, a loop or a `switch` that is neither declared not to throw nor shown, by the unit's fixpoint over its bodies and what their unsafe blocks may throw, not to end by an exception, is instead lowered with an exceptional continuation (`lower_excepting`, `unwind` in `clang/src/unwinding.cpp`; Annex K.2): every entry whose version the statement's normal continuation changes before what follows it, or every entry where no route reaches that, gets a version no fact describes, then `leave_scopes` runs the destructor of every live local the exception leaves, as at a return, and the exception enters a handler that may catch it (TCB-EXCEPT-005) or the path ends at an `ExceptionalExit`; a declarator after the first of a declaration has its own, since the locals before it are alive; and elaboration drops the continuation only where every site is a call `shown` not to throw. That correspondence -- the written set, the sites a statement owns, and the sites left exposed (`uncovered`) -- is trusted with the rest of the lowering; the mutation rows `unwinding-statement-edge`, `unwinding-written-unknown`, `unwinding-covered-sites`, `unwinding-later-declarator`, `unwinding-prune-shown`, `unwinding-walk-exceptional` and `destructor-throw-unwinds` break each part. The fixpoint reads every site of each body as Clang resolved and declared it (`body_throwing_sites`, `first_unshown_site`): a standard-library operation is a site unless its declaration is non-throwing, whatever summary models its value, so a function running `push_back` is not shown not to end by an exception, and nor is a function or constructor calling it, since unwinding would run the destructor where nothing shows its precondition holds (TCB-EXCEPT-003). A parameter passed by value whose destruction runs such a destructor is scheduled at entry as a local of the function's outermost block (`schedule_parameter` in `clang/src/passed_objects.cpp`), so the function owes the precondition at each return, past its last statement and at each exceptional exit, at the values its leaves then hold, inaccessible members included. C++ leaves open whether the parameter is destroyed there or where the calling full-expression ends ([expr.call]); the two agree because only the function writes the parameter and a verified destructor writes only its own object, and that argument is trusted. The caller's side is what makes the function run: the parameter is initialized only by an implicit copy or move of an object the body tracks or by a braced list, only of a function the unit marks verified (`passed_object`, `EffectEvent::passed`), and every other argument of the call, which C++ may evaluate after it, is a site elaboration refuses unless it is shown not to throw, whether or not its statement has an exceptional continuation (`argument_sites`, `ExposedCall::initialized`). A list builds an array or a class part by part the same way: a later element's site is refused unless it is shown not to throw where an earlier base, member or element runs a destructor of the program's, which the exception would destroy before any modeled lifetime holds it (`follows_destroyed_part`, `collect_building`). A class whose destructor is not verified stays an unmodeled type (CLASS-015, 36.4). Regressions: `e2e_passed_objects` and `parameter_destroyed_*` and `argument_destroyed_*` in `negative_struct_values`, with mutation entries `parameter-destroyed`, `destroyed-parameter-*`, `passed-object-*` and `aggregate-part-*`, and `built_*` in `negative_struct_values`; `e2e_destructors`, `negative_destructors`, the destructor construct of `e2e_safety_subset`, `methods_lifetime_members` in `negative_verified_methods` and `entry_destructor` in `negative_entry_values`; mutation entries `destructor-run-at-scope-exit`, `destructor-run-at-return`, `destructor-handed-members-site`, `destructor-throw-unwinds`, `destructor-exposed-call-recorded`, `destructor-exposed-call-throwing`, `destructor-postcondition-old-only`, `destructor-override-checked`, `destructor-override-past-generated`, `destructor-generated-widens`, `destructor-member-destruction-owed`, `destructor-if-initializer-scope`, `destructor-for-initializer-scope` and `destructor-loop-decision-outer`; for the sites a library operation adds, `e2e_exceptional_flow` and `negative_exceptional_flow`, with mutation entries `unwinding-condition-edge`, `unwinding-switch-edge`, `library-throwing-recorded`, `library-throwing-fixpoint` and `library-throwing-constructor`.

**Reference members a destructor writes through, as implemented.** A class every data member of which is an lvalue reference to one unrefined integer or `bool` object is followed by the Clang bridge (`SPEC.md` CLASS-044, RFC 0076; `bound_members` in `clang/src/bound_members.cpp`). Three correspondences carry it. The constructor: every constructor of such a class is admitted only when Clang's resolved initializer of each member is exactly the name of a parameter taken by lvalue reference to the member's type, and nothing else in the definition names that parameter (`bound_parameters`); a copy, a move, a delegation and a constructor defined in another unit are refused. That the constructor neither reads nor writes the object rests on this count of names, and a construction in a verified body hands the variable as a value read and takes nothing back (`lower_constructed` in `clang/src/constructed_objects.cpp`). The destructor: its clauses and its body read the member as a value the destructor takes after the places of its object, passed by reference (`BoundMembers::restate`, `stated_bound_member`, `enter_bound`, `return_bound`); the body holds it as a place every other such place may alias, so no fact about one survives a write through another. The local: the declaring body records, for each member, the place of the variable Clang resolves the bound argument to, directly or through a local reference, and refuses an argument that is no such name, a place it does not hold as one unrefined integer or `bool`, and one place for two members; the record is made only outside the body of every loop and lambda, in a body that runs no unsafe code, so the place it names is the one alive at every destruction. Each run of the destructor (`run_destruction_step` in `clang/src/destructions.cpp`) reads every bound place before it writes any, owes the precondition over those values, gives each place the value the postcondition describes, and leaves every other place that may alias one of them at a value nothing states. A member function other than the destructor that names a member, a guard that is a temporary, a parameter, a member, an element, a copy or an argument, and a class template are refused, so no code the bridge does not follow reaches the object through the guard. The kernel, the axioms and the assumptions are unchanged: the value is one more parameter passed by reference.

**[TCB-OBJ-013]** A class whose bases are all ones it holds the members of -- each a class that is no union, no template specialization and declares no copy or move constructor of its own and no member template, itself deriving from such bases or from none, none of them a base subobject of the class twice, a virtual base reached along several paths being one subobject and one reached virtually and otherwise being two, where a polymorphic class with virtual bases is final -- is decomposed by the Clang bridge into one list of data members: each virtual base's members first, once, in the order the most-derived class initializes the virtual bases ([class.base.init]), then the members of each base that is not virtual, in the order Clang lays the bases out, then its own, each list of a base's being that base's own list without its virtual bases (`base_decomposition`, `decomposed_fields` and `record_fields` in `clang/src/base_subobjects.cpp`). The order of the bases that are not virtual and of the class's own members is checked against the offsets Clang reports (`clang_getOffsetOfBase`, `clang_Cursor_getOffsetOfField`), and a class whose layout does not order them so is refused; a virtual base is placed by the most-derived class, so its members are listed in initialization order instead. The one list is the correspondence: every consumer of a record's members -- the representation's components (`convert_type`), a member's position (`field_index_of`), the receiver's places (`base_storage`), aggregate initialization (`collect_leaves`, `value_initialized`), and copies (`user_provided_copy`) -- reads it, and a member of a base is found in a derived class's list by its declaration, the same cursor wherever it is reached (`base_positions`), so the shared base of a diamond is one component and a member of a second base is the component it stands at, not its position in its own class; a consumer counting another list, or a base member numbered as in its own class, would let one member be read as another. Clang selects the declaration of a field even when one member hides another. The projection of a record value uses its index in the complete object. Diagnostic names qualify inherited fields whose spellings coincide. An access the bridge resolves to a place is renumbered through `base_positions`, by the class of the object the access names, or for an access without one by the innermost class definition or member function holding it (`field_index_of` and `enclosing_object_class` in `clang/src/access.cpp`). A conversion of a derived object to a reference to a base, implicit or written as a cast to the reference, or a `dynamic_cast` to one, which tests nothing ([expr.dynamic.cast]/5), is the base's value assembled from the object's components where `base_positions` places the base's members, bound as any assembled value is (TCB-AGGREGATE-001, `upcast_value` and `class_cast_value` in `clang/src/base_upcasts.cpp`); that every combination of member values is an object of the base holds of bases holding only data. A downcast -- a `static_cast`, a C-style cast or a `dynamic_cast` of a base to a reference to a class deriving from it -- is defined only where the object's dynamic type is that class or derives from it ([expr.static.cast]/2, [expr.dynamic.cast]/9, DEFINEDBEHAVIOR-017); it is modeled only where the object it converts, beneath its conversions to bases, is of the class cast to or of one deriving from it, so its dynamic type is too, and it is then that object, or its subobject of the class cast to (`downcast_origin` in `clang/src/base_subobjects.cpp`). Outside the pointer field accesses in TCB-OBJ-015, every other downcast is refused by name before the body is lowered: one of an object that may be a base subobject of an object of any class deriving from its own (a reference, `this`), one of a pointer, and one of a most-derived object -- a local, a parameter passed by value or a member, whose dynamic type is its own class ([intro.object]) -- of a class that is not the one cast to, whose behavior is undefined, refused wherever it is written, a path that never runs it included; outside the pointer comparisons of TCB-OBJ-015, the bridge refuses a `dynamic_cast` that tests a dynamic type, including a reference cast that would throw `std::bad_cast` (`unknown_dynamic_type` and `dynamic_cast_refusal` in `clang/src/refused_casts.cpp`), and `typeid` outside the direct comparisons in TCB-OBJ-015 is refused. Handed to a callee by reference, a base is the places its members stand at in the object, which take the call's post-state as a struct's places do (TCB-AGGREGATE-002; `ArgumentGroup::base` and `inside` in `clang/src/aggregate_effects.cpp`), and no other member of the object is written: an override the callee may reach writes none (CLASS-021), and a call whose unsafe code may write past the base is refused (TCB-UNSAFE-004). An object this body follows as one value is handed as a base only to a call that may write none of it, by any argument or pointer the common alias model does not keep apart from it (`handed_upcast`, and its check in `clang/src/calls.cpp`). A copy of a derived object into an object of a base's class is that same assembled value, so a copy or an assignment that read the object's first members instead would take another base's (`copied_operand` in `clang/src/aggregate_values.cpp`, `lower_whole_assignment`). An aggregate initializer gives each base its own braced element, in the order the bases are declared, followed into the base's members at the positions `base_positions` gives them, and value-initializes a base it gives none (TCB-OBJ-010); one that leaves a base's braces out is refused. Nonvirtual bases of a polymorphic class are decomposed by the same list, matched by declaration, and a base's member function called on a derived object receives the places of its base subobject in that object, a member named without an object being resolved in the class that holds the call. A base with a constructor or a destructor is constructed and destroyed as TCB-OBJ-011 and TCB-OBJ-012 state. Other unsupported bases still make the record unmodeled. The bridge refuses an escaping base pointer and a call on a derived object whose unsafe code may write past the base. Regressions: `e2e_base_conversion`, `negative_base_conversion`, `e2e_base_objects`, `negative_base_objects`, `e2e_multiple_inheritance`, `negative_multiple_inheritance`, `e2e_downcasts`, `negative_downcasts`, the base class conversion, downcast, multiple inheritance and virtual inheritance constructs of `e2e_safety_subset`, the refused twins in `negative_refused_twins`, the refined base members of `negative_refinement_types` and `prefix_base_components` and `second_base_components` in `negative_structural_cases`; mutation entries `base-decomposed-fields`, `base-decomposed-names`, `base-decomposed-data-only`, `base-decomposed-shared`, `base-decomposed-repeated`, `base-decomposed-refused-otherwise`, `base-decomposed-upcast-members`, `base-decomposed-upcast-positions`, `base-decomposed-virtual-first`, `base-decomposed-access-position`, `base-decomposed-receiver-position`, `base-decomposed-receiver-storage`, `base-decomposed-left-out`, `base-decomposed-initializer-braces`, `base-prefix-member-access`, `base-prefix-reference-cast`, `base-prefix-initializer-offset`, `base-prefix-handed-written`, `base-prefix-handed-reached`, `base-handed-to-unsafe-code`, `base-group-member-positions`, `base-group-own-members-apart`, `base-assigned-from-derived`, `base-copied-from-derived`, `base-call-write-scanned`, `base-assignment-scanned`, `value-initialized-implicitly`, `value-initialized-zero`, `downcast-defined-only`, `downcast-most-derived`, `dynamic-cast-upcast`, `dynamic-cast-refused` and `typeid-refused`.

For a nonvirtual diamond of data-only classes, the same field declaration
can identify several members. `separate_branches` covers direct branches
that each inherit the same nonempty record of nonvolatile integer or
Boolean fields. Neither the derived class nor a branch adds fields. There
are no declared methods, specializations or bit-fields in this model.
The branch order comes from the same checked Clang layout. Each branch
embeds a consecutive copy of the base fields. A qualified access composes
the two resolved conversions to find its field in the complete object.
Converting to the common base without a unique branch has no such map.
A single member declaration cannot justify that conversion. RTTI and
effectful hierarchies retain their separate uniqueness checks.

For a partially modeled record, the bridge records which field ordinals
it omitted. A read first resolves the declaration in the complete record.
An omitted field has no projection. Each earlier omission reduces the
projection index by one. This mapping applies only to the abstract value.
It gives no storage identity or access right to an omitted field.

A direct const reference to a nonempty base of a named const automatic
object reuses the source paths only after checking that every projected
index is unchanged. An offset or reordered base needs a path mapping
and is refused by this binding route. The separate virtual call checks
continue to apply. The hidden member tests check a write through one
base, a projection from a result, a hidden uninitialized field and a
nonprefix binding. Block-scope using declarations have no runtime
operation. The Clang declaration selected at each use determines its
contract (EXPR-001).

**[TCB-OBJ-014]** Three member function forms are read by correspondence code the kernel does not see. A member function with an explicit object parameter (C++23), `f(this C& self)`, has no implicit object: its object is that parameter, and a call `o.f(x)` hands `o` to it as any argument is handed to its parameter (`SPEC.md` CLASS-003, CLASS-012). The C API reports no such property, so the Clang bridge reads it from the first parameter's own tokens, which begin with the keyword `this` only in that declaration (`explicit_object_member` in `clang/src/signature.cpp`); such a function is given no receiver (`member_standing`) and no implicit object wherever one is asked for (`has_implicit_object`), and the projector writes its contract probes as static members taking the parameter list without the `this` (`project_contracts` in `compiler/frontend/src/projection_declarations.cpp`), so a misread would either hand the object twice or not at all, and Clang rejects the probes rather than a proof going wrong. A deduced explicit object is checked as a template parameter after substitution. A static member function named through an object, `o.f(x)`, or a static operator written on one, `T{}(x)`, is the call its class names, and C++ evaluates that object and discards it ([expr.ref], [over.call.object]); the call is lowered with the object left out, which is the correspondence only where evaluating it does nothing, so the bridge accepts only a variable that is not thread-local, a parameter, a member of one named with `.`, the implicit object, or a temporary of a class with no member, base, constructor, destructor or virtual function made from an empty initializer, and refuses every other object by name (`inert_object` and `static_call_refusal` in `clang/src/call_objects.cpp`); dropping an object with an effect would lose a write a claim may depend on, which the base implementation did. And the projector reads the ordinary decl-specifiers written among a verified function's return type -- `static`, `inline`, `constexpr` and the rest -- as the declaration's own and gives `result` the type without them, or the trailing return type where one is written, after the parameter list or its qualifiers (`SPEC.md` WORD-015, `GRAMMAR.md` 43; `declaration_specifiers_among` and `trailing_return_type` in `compiler/frontend/src/recognizer_functions.cpp`, `result_type` in `compiler/frontend/src/projection_declarations.cpp`); `pure` or `unsafe` after such a specifier is refused by name. TCB delta: none in the kernel; the correspondence code named here. Regressions: `e2e_member_forms`, `negative_member_forms`, the static operator unit of `negative_operator_calls`, the refused twins of `fixtures/member_specifiers.cpp` and `fixtures/member_forms_cxx23.cpp` in `negative_refused_twins`, and `unit_recognizer_test`; mutation entries `member-explicit-object`, `member-explicit-object-probe`, `member-explicit-object-deduced`, `member-static-object-evaluated`, `member-static-object-member-access`, `member-static-object-thread-local`, `member-specifier-result-type`, `member-specifier-pure-after`, `member-specifier-unsafe-after`, `member-specifier-deduced-return`, `member-trailing-return-result`, `member-trailing-return-qualified` and `unsafe-rebind-static-operator`.

**[TCB-OBJ-015]** The complete-object model extends the trusted Clang
correspondence. For a final class the most-derived constructor owns its
direct virtual bases. They precede nonvirtual bases. Construction and
exceptional cleanup must agree on each virtual base's canonical declaration
and on the prefix already constructed. An intermediate destructor can use
its complete contract only when skipped virtual destruction has no program
effects and receiver leaves do not overlap another step.

A field access through base pointer conversions retains the original
pointer parameter, version and mapped field. Its access still owes the
ordinary capability. A static downcast needs the original object to include
the target unambiguously. Direct comparisons of `typeid` expressions use
the standard library's resolved equality operator and canonical classes of
by-value parameters, including polymorphic base views. A reference parameter
or a pointer alone never establishes the dynamic class.

Verification semantics `cppl-verification-27` follow built-in address
formation, upcasts, live dereferences and successful dynamic casts back
to the same by-value parameter. A pointer miss yields null. A failed
reference cast or null polymorphic dereference cannot establish a normal
result. Classification of an unevaluated class operand depends on checking
virtual methods, conversion functions and destructors throughout its bases.
Direct local closure aliases preserve the original capture storage. A named
call operator must resolve to that closure class (EXPR-029, COVERAGE-029).

For the same verification version the trusted correspondence includes
the selection of guarded scalar definitions by Clang USR, checks on the
carrier and arity, and the substitution of all arguments into the guard.
Refined input domains are mandatory even when a body ignores the input.
An imported declaration still requires the consumer's matching statement
and complete dependency checks. The indexer contributes only local export
cursors, including for comparison of erased linkage and ABI. A BMI
contributes no evidence (DEP-009, PURE-008, MODULE-002, TUBOUND-004).

Each characterized result inserted into a clause moves all later source
binders, including references in index terms. The compiler must check the
original scope first. It must keep application IDs distinct, reconstruct
the same guarded obligations at collection formation and access, and use
only the verified normal postcondition and congruence at equal arguments.
The kernel checks the resulting statement. Correct binding to the source
is a correspondence obligation (SPECEXPR-006, FORALL-001, EXISTS-001).

Verification semantics `cppl-verification-24` extend this correspondence
to single-name class type-ids and pointer casts compared to `nullptr`.
The bridge checks the shape of the type-id before taking the canonical
class from Clang. A reference to the name inside a pointer type-id is
insufficient. A typed null stays null. For an address the bridge requires
built-in address formation on a by-value parameter and checks the source
view against the complete object. Its bounded base walk must establish
unique subobjects and public inheritance before a missing target can
mean failure. A cast to `void*` selects the complete object. The result
is a Boolean, with no pointer capability or access right. These checks
are trusted frontend code. The arithmetic search may split on a negated
equality guarding a machine result. Both branches need kernel evidence.
Neither change adds a kernel rule or axiom.

These changes and the virtual capability comparison extend the trusted
frontend and resource checks. They add no kernel rules, axioms or implicit
assumptions. Verification semantics `cppl-verification-20` invalidate older
interfaces and proof caches. Tests include `e2e_contract_boundaries` and
`negative_contract_boundaries`, with mutations for complete construction,
unwinding, intermediate cleanup, pointer origin, RTTI and override grants.

For a deduced return the bridge takes the type from Clang's definition.
`restates_parameters` in `elaborate_contracts.cpp` must check the
contract probe against that signature, including the result. A mismatch
could change a conversion, the width of an operation or a member lookup.
Abbreviated parameters are instantiated with the body's probes.
A constraint depending on an earlier parameter can move to a requires
clause in the analysis text. Its runtime spelling remains in the erased
program. ERASE-019 still applies to proof-only references, including
ones that could instantiate an enclosing class. These checks extend
frontend correspondence without new kernel rules or axioms
(`negative_deduced_results`, `negative_proof_instantiation`,
`negative_refused_twins`, `unit_projection_test`).

The member-function model adds no kernel rule, no axiom and no logical assumption: a member function is the verified callable a function is, with more parameters. It grows the correspondence TCB by the receiver lowering, the implicit-object resolution of `this` and member accesses, the object places of a member call -- a pointer's included -- and the validity accounting of places received by reference, all in the Clang bridge (section 7).

**[TCB-AGGREGATE-001]** A struct value that flows whole in a verified body -- returned, passed by value, handed to a reference parameter, copied into a local, assigned -- is assembled by the Clang bridge from the places the body tracks it as, one per scalar or modeled sum leaf (`Aggregate` in VIR; `clang/src/aggregate_values.cpp`), and the obligation layer binds it on the path that evaluates it as a fresh value of the struct's type, supposing of it only that the projection of each leaf is the value it was assembled from (`bind_assembled` in `compiler/obligations/src/aggregates.cpp`, called by the path walk in `contracts_evaluation.cpp`). The formal core has no constructor for a struct value, so this supposition is the correspondence: it says that an object of the type with those member values exists, which holds of every type assembled, a record or an array whose every member is a modeled scalar, sum, record or array, with no base but one whose members it holds as its own (TCB-OBJ-013), no union and no unmodeled member, so that every combination of member values is a value of the type. Each operand must stand for the member at its position and with that member's type, which is checked again where the equations are formed and refused otherwise; a supposition of the wrong member would be a false fact. A leaf the body does not track is read only where it provably holds the value it arrived with -- a member of a by-value parameter the body never writes, read as the parameter's projection -- and is refused anywhere else. An assembled value is given no term outside the path that binds it, so a pure function whose body assembles one is not a definition. A struct value flowing in is taken member by member: each leaf is bound to the value's member at the leaf's own declared type, so a refined member owes its refinement there as an aggregate initializer's does (`TCB-OBJ-003`). A braced list returned or assigned whole (`return {a, b};`, `p = T{a, b};`) is the object C++ list-initializes from it: its members are taken as a local's aggregate initializer's are (`TCB-OBJ-010`), its elements evaluated in the order written, each member bound to a fresh version at its declared type, so a refined member owes its predicate there, and the value is assembled from every one of those versions, each standing for the member at its path, which is checked where it is assembled (`lower_braced` in `clang/src/braced_values.cpp`); an assignment forms every member before it writes any. A sum leaf carries its state and its payload projections together. `supposed_equal` in `aggregates.cpp` must describe each projection or refuse the value. A conditional initializer or return evaluates only the selected object, including its call obligations and effects (CONSTRUCT-049). Regressions: `e2e_struct_values`, `negative_struct_values`, `e2e_braced_values`, `negative_braced_values`; mutation entries `aggregate-leaf-equations`, `aggregate-leaf-order`, `braced-return-lowered`, `braced-refinement-owed`, `braced-assignment-formed` and `braced-assigned-value`.

**[TCB-AGGREGATE-002]** A copy or a move of a struct is read as the value it copies only where C++ defines it memberwise ([class.copy.ctor], [class.copy.assign]): its class, and the class of every member and element at any depth, provides no copy or move constructor, or assignment operator, of its own. The memberwise route refuses a user-provided operation by name (`user_provided_copy` in `clang/src/aggregate_values.cpp`); a defaulted one runs none and is accepted; a constructor or assignment template a copy could select instead is a member template the proof-only text instantiates, which refuses the unit before any body is lowered (`SPEC.md` ERASE-019); any other constructor is refused. A struct the body tracks member by member and hands to a reference parameter is one group of places (`clang/src/aggregate_effects.cpp`). Where the call may write it -- through a mutable reference, or through any reference to an object that is not `const` when the callee may run unsafe code (`TCB-UNSAFE-004`) -- the call leaves one fresh post-state value of the struct's type, of which only the callee's postcondition is supposed; each leaf is rebound to its own member of that value and charged its declared type; every leaf of the type must be one the body tracks, as a body does each member of a parameter such a call may write, since a leaf it does not would keep reading the value it held before, so the call is refused otherwise; and the write reaches whatever the common alias model does not keep apart from any of its places (`TCB-OBJ-008`). Where no write of the call can reach its places, it keeps its value. A whole assignment reads the right operand first (C++17 [expr.ass]), then writes every leaf through the write a member assignment makes, under the same coverage check. Regressions: `negative_struct_values`, `negative_unsafe_reach`, the copy and move assignment constructs of `e2e_safety_subset`; mutation entries `struct-group-effect`, `struct-group-rebound-member`, `struct-group-unsafe-writes`, `struct-group-writes-reach-aliases`, `struct-copy-user-code`, `struct-copy-member-user-code` and `struct-copy-constructor-kind`.

When an automatic local instead runs a user-defined copy or move,
`local_construction` takes the constructor Clang selected and checks
its identity against the verified definitions in this unit. The source
must be a named object of the same class, fully initialized, tracked
member by member, with no escaping address. A reference parameter,
subobject, temporary or the destination itself cannot be that source.
The checked special member takes one live source on entry, disjoint
from the fresh destination. The class has direct integer or boolean
members without bases, mutable fields or member refinements.
The separate memory safety profile retains its own admission rules.

The call owes the actual precondition. Only the normal continuation
uses the constructor's postcondition for the new object. A move also
produces one new version of its writable source. `aggregates::post_states`
rebinds every source leaf so aliases observe that version, and the
ordinary write checks charge the whole-object refinement. The loop
scan and exceptional continuation account for those writes. No source
value is transferred by default and no moved-from value is presumed.
These checks belong to the Clang correspondence boundary under
`STORAGE-007`, `STORAGE-008` and `CONTRACT-011`. Both constructor suites
and `scenario_classes_copies_and_moves` exercise the distinction.

**[TCB-AGGREGATE-003]** An object a reference parameter designates, of a record or array type whose every member is modeled and whose refinements can be checked at each write, is tracked by the Clang bridge member by member, as the implicit object is (`TCB-OBJ-006`, `TCB-OBJ-007`): one place per scalar leaf, each enters the body as the projection of the parameter's value at entry, and each is caller storage, so every other reference, the implicit object, a dereference, a call's write and an unsafe block may reach it (`clang/src/lowering.cpp`; STORAGE-011 grants a reference parameter no ownership). A member call on it and a call handed it take each leaf's effect through the existing paths (`TCB-OBJ-008`, `TCB-AGGREGATE-002`), and a write to a member is the one write. A normal return hands back, as the parameter's post-state, the value its leaves assemble there, bound where the return stands as `TCB-AGGREGATE-001` binds any assembled value, and charges each leaf whose version was not established its refinement (`TCB-OBJ-009`); a post-state that kept the value the parameter arrived with would let a callee's contract claim what its writes undid. An object whose own type, or a record or array member's type, states a refinement is kept as one place, which is read and never written: a write to one member would never be charged the predicate of the whole. A case split whose subject the body assembles binds that value where the split stands and reads the binding. A clause reads an element of a `std::array` a reference designates as the parameter's projection at the state the clause describes, as it reads a member of a struct. An element of a member `std::array` of what a pointer designates is never formed as a place of the body, only as the dereference it is, and one selected at a term is refused by name (`pointee_bounds` in `clang/src/formed_places.cpp`). An element selected at a term is followed into its members and the arrays it holds: its place is named by the path and by the value of every index on it, two accesses are one place only where every index is one term, and each index owes the extent of the array it selects in (`symbolic_element_at`). Through a pointer, the first subscript owes the extent its capability states and each later one the extent of the member array's type. `p->m` and `p[0].m` are paths of different shapes to one member, so a write through either is taken to reach the other (`may_alias`). An update of a refined pointee requires permission and a proof about the resulting whole. The pointer supplies no fact about the old value. Pinned by `e2e_selected_elements` and `negative_selected_elements`; mutation entries `selected-element-terms`, `selected-element-each-bound`, `selected-element-refined-pointee` and `selected-element-first-object`. Regressions: `e2e_member_storage`, `negative_member_storage`, and the refusals `negative_verified_storage` and `negative_verified_methods` keep for an object read after a write through another reference; mutation entries `reference-object-leaves-external`, `reference-object-post-state`, `reference-object-refined-whole`, `reference-aggregate-witness` and `std-array-element-not-through-pointer`.

**[TCB-AGGREGATE-004]** A structured binding declaration in a verified body is lowered by the Clang bridge as C++ [dcl.struct.bind] defines it for a class of the program's own and a built-in array (`clang/src/decompositions.cpp`): the decomposition declares a variable, an aggregate local initialized from its initializer as any copy is (`TCB-AGGREGATE-001`, `TCB-AGGREGATE-002`), or, for a reference bound to an object, no variable at all; and each name is a reference local whose referent is the member or element its position selects, the i-th non-static data member in declaration order or the i-th element, of that variable or of the object the initializer designates. So every read, write, loop, call and nested effect reaches the member through the referent, as through any reference local, and the write scans that decide which places a loop carries and which parameter members a body follows resolve a name to the same member (`binding_access`, called from `written_storage` in `clang/src/write_scan.cpp` and from the parameter scan in `clang/src/lowering.cpp`). libclang exposes a decomposition only as an unexposed declaration whose children are its names, with no mark of whether Clang decomposed it member-wise or through the tuple-like protocol, whose `get` may return anything. The bridge therefore allows the known component order of standard pairs, tuples and arrays and refuses other classes declared in system headers, and every decomposition in a unit that declares a specialization of `std::tuple_size` other than the library's own, in a system header too (`implementation_entity`, `TCB-SOURCE-010`). A name bound to a bit-field designates the bit-field (C++ [dcl.struct.bind]), so it is an access of that member as `TCB-AGGREGATE-005` models one: the member a name designates is read from Clang's member numbering, the same one the decomposition's steps use (`bound_member`), and a read through the name, a store through it and a `const` reference given it are those of the member (`accessed_bit_field` in `clang/src/bit_fields.cpp`); a bit-field the model does not cover is refused by its reason where the decomposition is declared. A direct record member of a reference decomposition retains the path from the initializer to its tracked leaves. A second decomposition extends that path. Naming a member reads no value and does not initialize its storage. A class with a base, a record member of a by-value decomposition, static or thread storage, and a reference to storage reached through a pointer or the implicit object are refused by name. The walk that orders side effects inside an expression keys each read by the variable it names, and a name a decomposition binds is not one, so an expression that names one is refused if anything below its outermost operation writes: an assignment, an increment or decrement, or a call that may write. Regressions: `e2e_structured_bindings`, `negative_structured_bindings`, `e2e_bit_field_bindings`, `negative_bit_field_bindings`, the CONSTRUCT-112 row of `e2e_safety_subset`, `third_party_tuple_protocol` in `negative_third_party_headers`; mutation entries `binding-copy-is-alias`, `binding-member-order`, `binding-element-order`, `binding-tuple-size`, `third-party-tuple-size`, `binding-library-class`, `binding-bit-field-widened`, `binding-bit-field-member`, `binding-bit-field-unmodeled`, `binding-unsequenced`, `binding-call-may-write`, `binding-written-storage` and `binding-parameter-followed`.

Whole struct values add no kernel rule, no axiom and no logical assumption: a struct value is still observed only by projection. They grow the correspondence TCB by the assembly of a value from tracked places and the reading of copies and groups in the Clang bridge, and by the binding of an assembled value in the obligation layer; a contract proven through them rests on that correspondence, which no earlier verification semantics stated, so it is `cppl-verification-6`. Following an object a reference designates member by member, and a `std::array` member of the implicit object element by element, grows the same correspondence code; it changes which places a member function's implicit object passes, and so what a recorded contract's parameter positions mean, so it is `cppl-verification-7`.

**[TCB-AGGREGATE-005]** A bit-field of the program's own struct or class (`SPEC.md` DECLCOVER-011, CONSTRUCT-122) of integer, `bool` or enumeration type, narrower than its declared type, is stored as an integer of its width and its declared type's signedness, which the formal core has at every width from 1 to 64; a full-width or padded bit-field retains its declared value domain, including the two values of `bool`. The bridge ignores padding only for value reasoning and leaves layout to Clang. The Clang bridge records the width on the member's type (`Type::bit_width`, from `clang_getFieldDeclBitWidth`), on every route that types the member -- the record's decomposition, the implicit object's leaves, a pointee's places and a clause's reads (`bit_field_type` in `clang/src/bit_fields.cpp`, called from `clang/src/types.cpp`, `clang/src/signature.cpp` and `clang/src/formed_places.cpp`) -- and elaboration states such a member at its width (`convert_type` in `compiler/elaboration/src/elaborate_expressions.cpp`). The correspondence is that C++ makes a bit-field hold exactly the values of its width ([class.bit]) and its value read exactly that value at its declared type, which then promotes by the width as Clang records: a read is the storage widened to the declared type (`widened_bit_field`), whether it names the member or a structured binding's name for it (`TCB-AGGREGATE-004`), and any route that would read it at another width is refused. Every store, a store through a structured binding's name included, reaches the member through `BodyLowering::bind` (`clang/src/lowering.cpp`), the one write of a place, which converts the value into the storage and marks the conversion as a store (`stored_in_bit_field`); the obligation layer owes, at every store, that the storage holds the value, signed or unsigned (`Definedness::BitField`, `store_needs_room` in `compiler/obligations/src/definedness.cpp`), because C++ leaves the value of a bit-field given one it cannot represent to the implementation in every mode (C++20 [expr.ass], [dcl.init]) and `SPEC.md` ARITH-008 relies on no implementation-defined value. A store this missed would let a body claim the value it wrote, or the one an implementation keeps, where the other is stored. A bit-field is a place of its own, apart from its neighbours (`TCB-OBJ-007`). An unnamed bit-field is not a member and is left out of the members the bridge numbers (`record_fields` in `clang/src/cursors.cpp`), so a member's number, an aggregate initializer's element and Clang's member numbering agree. A `const` reference to a bit-field binds a temporary holding its value ([dcl.init.ref]; `is_prvalue` in `clang/src/call_objects.cpp`). Updates compute in the promoted or common type before the checked store (`SPEC.md` ARITH-013). For a refined bit-field the VIR preserves the declared refinement identity and indices beside the storage type. The common membership check in `contracts_membership.cpp` uses that predicate's resolved self type. Only a strictly wider machine type of the same signedness can receive a different integer storage type, by a kernel conversion. Predicate validity and store representability are separate obligations. This extends trusted lowering and obligation generation without adding a rule or an assumption. Volatile access, union fields and nonliteral bit-field default member initializers are refused (`TCB-OBJ-010`). Taking a bit-field's address and binding a non-const reference to one are ill-formed and Clang refuses them. Regressions: `e2e_bit_fields`, `negative_bit_fields`, `e2e_bit_field_bindings`, `negative_bit_field_bindings`, the bit-field twin of `negative_refused_twins`, `negative_signed_arithmetic`, `negative_verified_methods` and CONSTRUCT-122 of `e2e_safety_subset`; mutation entries `bit-field-storage-width`, `bit-field-elaborated-width`, `bit-field-receiver-storage`, `bit-field-clause-width`, `bit-field-pointee-storage`, `bit-field-read-widened`, `bit-field-store-marked`, `bit-field-store-bound`, `bit-field-bind-converts`, `bit-field-update-read-widened`, `bit-field-padding`, `bit-field-refinement-widened`, `bit-field-refinement-retained`, `bit-field-union-refused`, `bit-field-unnamed-skipped`, `bit-field-const-reference-temporary` and `bit-field-default-initializer` and `bit-field-default-range`.

**[TCB-AGGREGATE-006]** A refinement a record or array type states of the whole (`type Ordered = Pair where (self.a <= self.b)`), as an object's own type or as the type of a member or element at any depth, is owed of every logical version of an object the Clang bridge tracks member by member -- a local, a parameter by value or by reference, an element selected by a term, a modeled pointee, the variable a structured binding declares, and a member function's implicit object (`SPEC.md` Annex I.6, I.9, REFINEOBL-002, REFINEOBL-007, REFINE-055). No single write establishes such an object, so the bridge keeps, per tracked leaf, the version at which the refinements of the objects it lies in were last owed (`Local::refinement_owed` in `clang/src/places.hpp`); a leaf whose current version differs is unowed, and an unowed leaf of a registered object makes the bridge bind, at the next owing point, the value every refined level the leaf lies in then assembles (`TCB-AGGREGATE-001`) as a fresh version at that level's declared type, which owes its predicate (`owing_objects` in `clang/src/refined_objects.cpp`). The owing points are where a declaration's initializer has run, where an assignment, compound assignment, increment or decrement has stored every leaf it writes (`assign_then`, `update_then` in `clang/src/writes.cpp`), where a call that wrote the object has returned and before anything later in the same expression writes it again -- the assigned value of an assignment (`owing_in_turn`), of a whole assignment (`clang/src/aggregate_effects.cpp`), a returned call (`clang/src/selections.cpp`), an operand a comma discards (`clang/src/nested_effects.cpp`) -- where a constructor completes a member from its mem-initializer -- a braced list of a member of class or array type, leaf by leaf -- or its default member initializers (`clang/src/constructions.cpp`), and at every statement boundary (`lower_statements` in `clang/src/control.cpp`), which bounds every other write, an unsafe block's included. The accounting fails closed: every new version is unowed, and only three are marked owed without an obligation -- a parameter's and the implicit object's entry version, whose validity is an entry premise; the version a loop carries to its head, whose value on entry and at the end of each iteration was owed where it was written, and of which nothing is supposed beyond the invariant; and a version an owing point has just charged. A write the model could miss would leave a version neither owed nor supposed, never one supposed valid. An object whose refined level is written where it cannot be assembled whole is refused rather than left owing nothing, and a local declared without an initializer, or a member a constructor leaves default-initialized, whose type states such a refinement is refused by name. A member function's contract states, for each member of its implicit object whose type states such a refinement, that the member's leaves satisfy it: the formal core has no struct constructor, so the membership the type states is built of a binder standing for the member, and each projection path out of that binder is then replaced by the leaf parameter it reaches, which is the member's value there; a predicate reading the member other than through its members, or a leaf that does not stand for the member at its position and type, is refused (`object_membership` in `compiler/obligations/src/contracts_build.cpp`, from `Function::object_premises`, built by `receiver_premises` in `clang/src/refined_objects.cpp`). The correspondence is that a struct value is determined by its projections (`TCB-AGGREGATE-001`), so the predicate of the value the leaves assemble is the predicate with each projection read at its leaf. It is a precondition, except of a constructor, and a postcondition owed at every normal return, exactly as a refined leaf parameter's membership is; an override whose object has such a member is refused, as one with a refined scalar member is (`compiler/obligations/src/contracts_overrides.cpp`). Regressions: `e2e_refined_objects`, `negative_refined_objects`; mutation entries `refined-object-boundary`, `refined-object-initialization`, `refined-object-assignment`, `refined-object-update`, `refined-object-head-settled`, `refined-object-parameter`, `refined-object-whole-refinements`, `refined-object-indeterminate`, `refined-object-levels`, `refined-object-call-before-write`, `refined-object-call-discarded`, `refined-object-call-returned`, `refined-object-call-whole`, `refined-object-receiver`, `refined-object-member-completed`, `refined-object-default-member`, `refined-object-entry-premise`, `refined-object-exit-premise`, `refined-object-premise-leaves`, `refined-object-override` and `refined-object-premises`.

The binding of a range variable uses the same element path as a subscript.
A copy takes the element's value while a reference uses its place. A later
index change cannot retarget the binding. The declared refinement must
survive resolution of array aliases (`e2e_range_elements`,
`negative_range_elements`, `refined_references.cpp`).

**[TCB-AGGREGATE-007]** A reference local to an object of class or array type (`SPEC.md` 12.9) holds no storage of its own: C++ binds it once, where it is declared, and every later use names the object it was bound to (C++ [dcl.ref]). The Clang bridge therefore resolves a name of one to what its initializer names, in the one access resolver every read, write, call, write scan and effect walk uses (`bound_object` in `clang/src/access.cpp`), so both names reach one set of places and no second copy of them exists to fall out of date. For an element chosen by an index expression the bridge stores the index terms at binding and checks formation there. For a pointee, binding requires a capability and writes still require permission (`lower_selected_reference` in `clang/src/selected_references.cpp`). Recomputing the index after a write could select another object. Out-of-bounds bindings, an object chosen by a condition, a base subobject and storage of static or thread duration are refused. A reference bound to a prvalue keeps that temporary alive and is the only name it has (C++ [class.temporary]), so it is tracked as an object of its own, initialized as a local is. The object owes the refinement its own declaration states at a write through either name (`TCB-AGGREGATE-006`), and a reference stating one its object is not declared with is refused. An unsafe block or an effect inside an expression that names the reference names the object. Regressions: `e2e_object_references`, `negative_object_references`, `e2e_selected_references`, `negative_selected_references`; mutation entries `object-reference-resolved`, `object-reference-fixed`, `object-reference-own-type`, `object-reference-inside-extent`, `object-reference-refinement`, `object-reference-unsequenced`, `object-reference-unsafe`, `object-reference-read-whole` and `object-reference-member-written`.

For a reference local initialized by a direct same-type reference cast,
`binding_expression` also follows the named source checked by
`named_reference_source`. This extends trusted object identification
(MEM-004, MEM-006). The binding creates no place or destructor of its own.
The original object's destructor sees writes through either name at each
exit, including an early return (`e2e_destructors`, `negative_destructors`).

Bit-fields add no kernel rule, no axiom and no logical assumption: the core's integer types of each width carry the range. They grow the correspondence TCB by the bridge's typing of a bit-field's storage, the widening of its reads, the conversion of its stores and the numbering that leaves an unnamed bit-field out, and the obligation layer by the store's bound.

## 21.1 Virtual dispatch

**[TCB-VIRTUAL-001]** Override checking MUST preserve the substitutability rules defined by `SPEC.md`.

**[TCB-VIRTUAL-002]** A virtual call may rely only on pre/post/effect guarantees valid for the dynamic target set admitted by the call.

**[TCB-VIRTUAL-003]** Devirtualization used for proof MUST be justified by the same dynamic-type facts required by C++ execution semantics.

**[TCB-VIRTUAL-004]** A verified virtual function is verified against its own contract, and every override against the contract of each function it overrides by the obligations of `TCB-DISPATCH-003`; a call dispatched on the object's dynamic type is verified from the static type's contract only where every function it may run is such an override, verified in this unit (`SPEC.md` CONTRACT-014, CLASS-016, CLASS-017). Whether a function is virtual, and what it overrides, is read from Clang's resolved declarations, so an override that does not say it is one is checked as surely as one that does. What an override may write is compared with what the overridden function may write (TCB-DISPATCH-004), and measures are compared by TCB-TERM-005. Each capability an override requires MUST have a matching grant in the overridden contract (CONTRACT-014, CLASS-018). The trusted resource comparison checks contract provenance, the mapped parameter at entry, kind, path, null guard and extent. A conditional grant never supplies an unconditional demand. Sized grants match the same mapped count or equal typed integer literal. Other extent relations are refused. Regressions: `negative_virtual_functions`, `negative_verified_methods`; mutation entries `virtual-member-frame-checked` and `dispatch-recursion-ranking`.

**[TCB-DISPATCH-001]** The override set is correspondence code. The Clang bridge reads every virtual member function the unit declares, at any depth -- members of local classes in function bodies included -- with the functions Clang resolves it to override directly, and a dispatched call's targets are the transitive overriders of its callee among them (`DispatchIndex` in `clang/src/dispatch.cpp`). That set is every function the call may run only in a world closed at the unit, which is admitted only where no other unit can declare an override: the function or its class is `final`, or the class has internal linkage; or where the call shows the dynamic type of its object, which a variable, a parameter or a member holds, or which a constructor or a destructor of its class runs on (`settled_class`), whose class and bases then hold every override it may run; a class of external linkage that is not final may be derived from in a unit this one never sees, so a call through it is refused (`SPEC.md` TUBOUND-001). A call naming its function by qualification runs that function and is the statically bound call it is; one naming a pure virtual function with no definition here is refused. Every other call of a virtual function is dispatched, whatever its form: Clang's interface says of a call whether it is dispatched only where its callee is a member access, `b.f()`, so `dispatched_dynamically` asks that of the member access itself, and takes a call without one, a virtual operator's `b(x)`, `b[i]` or `-b`, as dispatched. The runtime scan of 36.2 asks the same function. A call that may run an override whose unsafe code may write the object it runs on is refused, since such code may write storage of a derived class no caller through the base holds (`TCB-UNSAFE-004`). Each target's contract is one the call's path relies on, so the caller's trust closure and totality follow every override (`contracts_evaluation.cpp`). An error here -- an override, a class or a linkage missed -- would let a call suppose a contract an unchecked function does not keep. Regressions: `negative_virtual_functions`, `e2e_trust_report_json`; mutation entries `virtual-call-dispatched`, `virtual-operator-dispatched`, `virtual-callee-of-the-call`, `virtual-callee-names-class`, `virtual-operator-boundary`, `virtual-open-dispatch`, `virtual-unsafe-override`, `virtual-qualified-abstract`, `override-unverified-refused` and `dispatch-relies-on-overrides`.

**[TCB-DISPATCH-002]** A class template may override a virtual function in a specialization no declaration of the unit shows until it is instantiated, so a dispatched call is refused wherever a class template, a partial specialization of one, or a class whose base is dependent, other than the implementation's own, derives from a dependent base or from the callee's class and declares a member of the callee's name (`DispatchIndex::templated_override`). A third party's header is no part of the implementation, a system header or not (`implementation_entity`, `TCB-SOURCE-010`), and a destructor it gives a class derived from one with a verified virtual destructor is an override like any other. A template of the implementation's is trusted not to derive from a class of the program and override its virtual function: the standard library's class templates derive from a user's type only where the standard says so, and none of those the implementation models does. Regressions: `virtual_template_override` in `negative_virtual_functions`, `third_party_mixin` and `third_party_destructor` in `negative_third_party_headers`; mutation entries `virtual-templated-override`, `third-party-override`.

**[TCB-DISPATCH-003]** The substitution obligations are built by the obligation layer from the two functions' stated contracts (`check_overrides` in `compiler/obligations/src/contracts_overrides.cpp`). The overridden function's parameter `j` stands at the override's position `r + j`, where `r` is the number of the override's implicit-object places, which stand first; the two must agree in kernel type, passing and result. Where the overridden function's implicit object has places, each is mapped to the override's place of the same member, found by declaration through the base subobject, and the mapping must be injective; an override whose implicit object has a place that cannot be so mapped is refused where that place would have to be compared. For each precondition of the override the kernel checks, for all of its parameters, that the overridden function's preconditions imply it; and that, under the overridden function's preconditions, for every post-state value of each position the override may write and every result, the override's postcondition implies the overridden function's. A pure virtual function with no definition is checked the same way and is a statement its overrides are checked against, not a claim, so the trust report neither counts nor lists it. An error in the mapping would check an implication other than the one a caller through the base supposes. Regressions: `negative_virtual_functions`, the virtual constructs of `e2e_safety_subset`; mutation entries `override-precondition-checked` and `override-postcondition-checked`.

**[TCB-DISPATCH-004]** An override MUST NOT be accepted with a write the overridden function does not have (`SPEC.md` CLASS-021). The footprints compared are the places of the implicit object each function may write, mapped as in TCB-DISPATCH-003, and the written parameters by position with their passing modes. A place of the derived class that the base does not have counts as a write the base does not have, except in a destructor, which ends the lifetime of every place. The dispatched caller makes unknown only what the overridden function may write, so a write missed here would leave a stale fact with the caller.

Virtual dispatch adds no kernel rule, no axiom and no logical assumption: a dispatched call is a call to the static type's verified callable whose path also relies on each override's established contract, and substitutability is two ordinary kernel obligations per override. It grows the correspondence TCB by the override set and the closed-world judgement in the Clang bridge and by the substitution obligations' construction in the obligation layer.

---

# 22. Templates, constexpr and compile-time C++

Templates are ordinary C++ mechanisms whose instantiated semantics are resolved by the selected C++ authority.

**[TCB-TEMPLATE-001]** Verification MUST be performed against the semantically instantiated entity, including substitutions that affect contracts, refinements, effects and proof expressions.

**[TCB-TEMPLATE-002]** A proof for one instantiation MUST NOT be reused for another instantiation unless semantic identity and all relevant dependencies are identical or a generic proof establishes the required theorem.

**[TCB-TEMPLATE-003]** Template constraints/concepts MUST NOT be promoted to formal proof facts unless `SPEC.md` explicitly gives them that meaning or a checked correspondence establishes the fact.

**[TCB-TEMPLATE-004]** Explicit instantiation and cross-TU template use MUST preserve the same verification metadata and trust dependencies as ordinary definitions.

**[TCB-CONSTEXPR-001]** A C++ compile-time result may be used as formal evidence only when the trust model explicitly relies on the selected C++ constant-evaluation semantics and the expression is within the modeled domain.

**[TCB-CONSTEXPR-002]** Compiler constant folding is not, by itself, proof evidence for an arbitrary formal proposition.

---

# 23. Exceptions and abnormal exits

**[TCB-EXCEPT-001]** Normal-return postconditions MUST NOT be assumed on exceptional exits.

**[TCB-EXCEPT-002]** If a proof depends on exception freedom, that property MUST be established by checked semantics or an explicit trusted assumption; it MUST NOT be inferred from the absence of an exception specification.

**[TCB-EXCEPT-003]** Stack unwinding, destructor execution and mutation occurring on exceptional paths MUST be included when they can affect facts used by a subsequent verified claim.

**[TCB-EXCEPT-004]** `noexcept` and exception specifications MUST be interpreted according to C++ semantics; they do not mean that the underlying code has been formally proved not to encounter every abnormal condition unless that is what the semantic rule establishes.

What the implementation does (`STATUS.md`, "C++ exceptions model"): a `throw`
statement on a verified path ends that path, which owes no postcondition
(TCB-EXCEPT-001), while evaluating a modeled thrown value owes what any
evaluation owes. The same continuation handles a `throw` selected inside an
expression. The bridge checks the condition once and evaluates the chosen
operand on its own path. It sequences earlier comma operands, and checks an
independent arithmetic sibling even on a route that throws, since C++ may
evaluate the sibling first. When a sibling could interfere, or cleanup
cannot be modeled, it refuses the expression. A normal call used as the
thrown operand supplies both the value and the storage versions it leaves.
An exception from the call itself carries neither its result nor its
normal postcondition.
Unwinding runs the destructor of each alive local whose class's destructor is
verified, the latest declared first, so a statement that may end by an
exception while one is alive, or inside a `try` block, has an exceptional
continuation that runs each, owing its precondition at what the statement may
have written, none of which keeps a fact; a site not lowered so is refused
(TCB-OBJ-012). A caller continues on its callee's normal return, and, inside a
`try` block, on each route into a handler (TCB-EXCEPT-005). A body that
throws is never unfolded as a definition. One classification is trusted, as
part of the bridge: an object of a standard exception class of
[std.exceptions] built from one string literal is thrown without a model of
its constructor, because that constructor has no precondition but a valid
string and touches no storage a claim states.

The exception analysis uses Clang's canonical function type for computed
`noexcept` specifications in C++17 and later. A declaration with an
unresolved specification supplies no non-throwing guarantee to callers.
The analysis recognizes a caught scalar throw by cursor identity, using
the same type comparison as handler dispatch. The protected region ends
before its handlers. Calls in the operand, rethrows and a nested lambda's
body require their own analysis. Treating an escaping site as caught would
omit an exceptional continuation. This extends the trusted Clang lowering
and invalidates earlier interfaces and caches (`cppl-verification-21`).
The kernel, its rules and its assumptions are unchanged. Regressions include
`e2e_exceptions`, `negative_exceptions` and `negative_noexcept_bodies`.

**[TCB-EXCEPT-005]** The Clang bridge routes an exception thrown where a
`try` block of a verified body is open to that statement's handlers (`unwind`,
`dispatch`, `enter_handler` in `clang/src/handlers.cpp`; Annex K.3): the
innermost `try` block open is found on the chain of statement lists the
exception's continuation passes through, as a block's end is (`catching`,
`open_scopes`), the destructor of each local declared inside it runs, the
latest first, and the handlers are tried in order. Which handler catches is
read from the types Clang resolved (`matches`): one naming the exception
object's type, through a reference or not, or `...`, catches it, and so does
one of a class that is an unambiguous public base of the object's, where every
class on the way is defined and no base on it is virtual (`plain_base`); one of an
arithmetic, enumeration, class or pointer type does not catch an arithmetic or
enumeration object of another type; where the types decide neither way, as for
a call's exception, whose type no declaration states, the handler and those
after it are each lowered, chosen by a value no fact describes. That
classification is trusted with the rest of the lowering: taking a handler not
to catch an exception it catches would drop a route a claim must hold on. A
handler's block is lowered from the state the exception leaves, outside the
loops, switches and handlers entered inside the `try` block, then what follows
the `try` statement; its parameter, where the block names it, holds the thrown
value only where the handler names the type a `throw` states, and otherwise a
value of its type no fact describes. A handler whose parameter is a reference
to a class object, and whose block names it, follows the exception object as
one place for each scalar member (`enter_handler`, RFC 0075): each holds what
the `throw` gave that member where a braced list of the class was thrown
(`lower_throw`, `lower_braced`) and the handler catches it for certain, the
members of the base where the handler names a base (`caught_object`), and
otherwise a value no fact describes. A rethrow throws the object holding what
those places hold where it stands (`thrown_again`, `rewritten`), so a write
through the handler's reference reaches the handler outside. That one object
is never followed by two handlers at once is what keeps those places current,
and the bridge is trusted to refuse the two forms in which it could be: a
rethrow inside a `try` block of a handler that follows its object (`rethrown`),
and a handler that follows its object inside the block of another that does
where nothing states what was thrown, which a call there may throw again. The condition of an `if`, a loop or a
`switch` that may end by an exception enters a handler from a state where only
what the condition itself may have written lost its value, since no branch has
run (`lower_deciding` in `clang/src/unwinding.cpp`, `lower_switch_dispatch` in
`clang/src/switches.cpp`). An unsafe block enters one from a state where nothing
the block may have written keeps a fact and no capability is left, and that path
counts as passing through the block (`lower_excepting`). A class object caught by value, a
parameter read through a reference to anything but a class object the bridge
follows, one of a class with a member it does not follow, a refined member or a
destructor of the program's, one of a type other than an unrefined
integer or `bool`, a rethrow outside a handler, and an exception
leaving the body of a lambda lowered where it is called are refused by name
inside a `try` block (`caught_parameter`, `expose_calls`), and
more than 64 routes into one statement's handlers are refused. Matching
a floating-point exception does not permit reading the parameter
(EXCEPTCONCUR-008, `handlers-floating-read`). The exception
object's destruction where a handler ends runs no code a claim states: a
verified body throws only a value the bridge models, a class with a
user-provided destructor refused at the `throw`, and a standard-library
operation throws an object of a standard exception class. The standard exception payload is opaque. Constructing it may fail before the named exception exists. The bridge must then keep other handlers reachable, including a handler for allocation failure. A constructor or destructor handler runs after subobject destruction. Falling off the end rethrows, so only an explicit return can end a destructor handler normally. Regressions include `thrown_objects.cpp`, `special_member_try_blocks.cpp`,
`e2e_exception_handlers`, `negative_exception_handlers`, `e2e_caught_objects`,
`negative_caught_objects`, `throws_in_try` in
`negative_exceptions`, and the try-block and catch-handler constructs of
`e2e_safety_subset`; mutation entries `caught-base-match`, `caught-base-public`,
`caught-base-unambiguous`, `caught-base-position`, `caught-value-bound`,
`caught-rethrow-written`, `caught-rethrow-base`, `caught-rethrow-inside`,
`caught-unstated-inside`, `caught-refined`, `caught-destroyed`,
`caught-thrown-list`, `handlers-dispatch`,
`handlers-leave-block`, `handlers-match-same-type`, `handlers-match-other-scalar`,
`handlers-parameter-bound`, `handlers-parameter-by-value`, `handlers-parameter-read`,
`handlers-exposed-in-try`, `handlers-edge-in-try`, `handlers-frames-outside`,
`handlers-pause-watches`, `handlers-rethrow` and `handlers-route-bound`, with
`destructor-throw-unwinds`, `unsafe-throw-while-alive` and
`unwinding-later-declarator` extended to it.

A verified function declared not to throw neither throws nor calls a function
that is neither declared not to throw nor verified, but in a `try` block whose
`catch (...)` catches each (`scan_caught`): either is refused by name elsewhere in
its body (`clang/src/noexcept_bodies.cpp`, `negative_noexcept_bodies`). A call of a
verified function of the unit is kept as a site that would end the program
(`terminating_sites` in `clang/src/throwing_sites.cpp`) and refused unless the
unit's may-throw analysis shows from the callee's body that no exception leaves it
(`compiler/elaboration/src/throwing.cpp`; mutation entry
`noexcept-verified-callee-shown`). An exception
reaching its end would end the program through `std::terminate`, which is no
exit a path models, and no exception freedom is proven (TCB-EXCEPT-002,
TCB-EXCEPT-004). The callee's declaration is what is trusted here: a callee
declared `noexcept` that throws terminates the program, as C++ says.

---

# 24. Concurrency and atomics

Concurrency creates behaviors not captured by purely sequential reasoning.

**[TCB-CONCUR-001]** A verified concurrent claim MUST use a concurrency model sufficient for the C++ memory-order, synchronization and interference properties on which the claim depends.

**[TCB-CONCUR-002]** Sequential value/version facts MUST NOT survive possible concurrent interference unless synchronization or ownership evidence justifies preservation.

**[TCB-CONCUR-003]** Data-race freedom MUST NOT be assumed merely because a sequential proof succeeds.

**[TCB-CONCUR-004]** Atomic operations MUST be modeled with their selected memory orders and permitted observations when those details affect the theorem.

**[TCB-CONCUR-005]** Unsupported concurrency semantics MUST fail closed for the stronger concurrent assurance claim; `unsafe` may mark runtime execution without creating proof facts.

---

# 25. Trusted Laws and explicit assumptions

`trusted law` is the production trusted proposition-admission surface defined by `SPEC.md`.

The native verdict constructor for a logical assumption takes the
generated obligation. It requires the explicit trust flag, a Law ID and a
name and rejects a proof, refusal or proof dependency. The trust closure
and both evidence inventories check the same condition again to detect
substitution after the verdict was issued. This check is part of the
existing obligation and reporting TCB. It relies on the frontend and
elaborator to preserve the declaration the author actually wrote. The
kernel receives the assumption only as an explicit premise of a
relative claim. No new axiom, kernel rule or source syntax is introduced.

**[TCB-TRUST-001]** A trusted Law MUST be explicit in source or in an equivalently explicit imported trusted interface artifact.

**[TCB-TRUST-002]** A trusted Law MUST be reported as `TRUSTED`, never as independently `PROVEN`.

**[TCB-TRUST-003]** A theorem derived from a trusted Law MAY be `PROVEN` relative to that premise, but its trust closure MUST include the trusted Law transitively.

**[TCB-TRUST-004]** Unsupported semantics, proof failure, timeout, solver `unknown`, unverified code, unsafe code, compiler crash or missing metadata MUST NOT create a trusted assumption automatically.

**[TCB-TRUST-005]** Trusted assumptions MUST be identified by stable semantic identity and source/import provenance, not only by display name.

**[TCB-TRUST-006]** Changing the proposition, premise, parameters or semantic identity of a trusted Law MUST invalidate every cached/imported claim whose trust closure depends on the previous assumption.

**[TCB-TRUST-007]** A trusted memory proposition such as `readable(...)` or `writable(...)` is an explicit assumption about the modeled storage relation; it does not perform runtime checking or mutate storage.

**[TCB-TRUST-009]** When a proof names a trusted Law as evidence (`SPEC.md` TRUSTED-006), the premise supposed for it MUST be exactly the proposition that Law states, over its parameters and under its premise. A component that could suppose a different proposition under the Law's name would hide an assumption behind a reported one, so the construction of that premise is part of the correspondence TCB.

A trusted memory Law (TRUSTED-003) has a content identity covering its
declaration, closed premises, types, refinements and extents. Its counts
owe definedness, membership and nonnegativity under those premises. A
declaration alone authorizes no access. Only a named entry request
(TRUSTED-010) introduces a permission. Logical evidence still cannot
name the permission.

The correspondence TCB now includes recognition of that entry prefix,
parameter and access matching, and separation of the body's grants from
the contract a caller must satisfy. The bridge resolves the requested
capability like an entry capability. Generation and independent coverage
reconstruct the instantiated domain, premise and exact prefix bounds.
A failed obligation prevents publication. The existing storage model
checks later accesses and revokes permissions across unsafe effects.
Erasure checks the evidence tokens and leaves the semicolon. No kernel
rule, implicit assumption or runtime validation is added.

Each application contributes the Law identity and use site to the
contract closure and the contracts proved through it. The interface
hashes the application as a premise, including the declaration identity.
Standalone logical evidence export and both memory safety profiles
refuse requests because they cannot certify this storage transition.

An indexed parameter restricts a memory Law in the same order as it
restricts an ordinary Law. The implementation checks index definedness
before assuming membership, even for an unconditional single-object
permission. The report retains the membership and the identity binds the
resolved domain. Global evidence lookup counts every memory Law before
it checks whether a unique candidate may be used (TRUSTED-009).

## 25.1 No hidden assumptions

The following are forbidden as hidden assumption sources:

```text
foreign binding annotations not reported as trust
compiler intrinsics silently treated as theorems
solver answers accepted without declared trust/certificates
standard-library models silently assumed exact
platform documentation silently treated as proof
runtime assertions silently promoted to static evidence
optimization facts silently promoted to contracts
unverified function declarations silently treated as verified summaries
```

**[TCB-TRUST-008]** Every proposition admitted without derivation MUST be traceable to an explicit trusted source or an explicitly enumerated primitive calculus rule.

In this implementation the trust report is built from a closure that fails closed. Each trusted Law a claim names is matched against its statement, identity, name and location, and two Laws with one identity, an obligation owned by no known contract and a result that names another statement are internal errors. The availability of a contract is computed over the call graph: a contract that rests, directly or through calls, on a local contract that is not established is not published, while a contract of another unit stays an explicit imported dependency. The laws, unsafe blocks, library models, validations and imports a body rests on pass to every claim about its paths.

---

# 26. `unsafe`, unverified code and runtime validation

`unsafe`, `UNVERIFIED`, `RUNTIME-CHECKED`, and `TRUSTED` are distinct assurance concepts.

## 26.1 Unsafe

**[TCB-UNSAFE-001]** `unsafe` permits runtime execution across a boundary where C++L does not establish its strongest static guarantees; it MUST NOT create proof evidence.

**[TCB-UNSAFE-002]** Effects of unsafe code on verified storage MUST be modeled conservatively unless a checked contract or trusted Law supplies the relevant facts.

**[TCB-UNSAFE-003]** An unsafe result MUST NOT acquire refinement membership, capability, range, lifetime, provenance or other formal facts merely because it crossed an unsafe marker.

In this implementation the model of an unsafe block is correspondence TCB, like the rest of body lowering (`clang/src/unsafe.cpp`). A block's statements are never lowered. Every place it could have written receives a fresh value that inherits no earlier fact and no refinement: what a pointer designates, the storage a reference parameter designates, and every local whose address the body takes or whose storage any unsafe block of the body reaches, since a block may keep an address and write through it later from a block that never names it. So does each object whose address unsafe code a call ran may hold (TCB-UNSAFE-004). An object declared `const` whose type has no `mutable` member keeps its value, since C++ leaves a write to it undefined ([dcl.type.cv]); a `const` reference and a pointer to `const` say nothing of the storage they designate. A name a structured binding declares counts as the member or element it designates (`named_declarations`), and reaching one place of an object reaches every place of it (`unsafe_reach`), so a block naming one binding reaches the whole object its decomposition makes or designates; the address of a binding is followed to its object by `escaped_locals`. A parameter the body does not follow and a block may rebind is refused. From the block on, the path holds none of its contract's capabilities, for a dereference in the bridge and for a verified call in the obligation layer's path walk (`compiler/obligations/src/contracts_evaluation.cpp`). Control that leaves a block by a `return`, a `goto`, or a `break` or `continue` of an enclosing loop or switch is a path of its own from the block's end state (`collect_exits`); a computed `goto` and a jump to a label before the block are refused. An exception that may leave a block is read from its statements, which are not lowered: each site there has the block's exceptional continuation, which runs the destructors of the locals alive and enters a handler (`statement_throwing_sites`, `lower_excepting` in `clang/src/unwinding.cpp`; TCB-OBJ-012, TCB-EXCEPT-005), a `throw` in a constructor whose constructed parts have no modeled destruction is refused (`lower_unsafe`), and each site that no `catch (...)` around the block catches (`uncaught_unsafe_blocks`) is recorded for the unit's may-throw fixpoint (`unsafe_throwing`, `first_unshown_unsafe` in `compiler/elaboration/src/throwing.cpp`). A site is a `throw`, a `new`, a `dynamic_cast` to a reference, a `typeid`, a call to a function not declared not to throw and each override a virtual call may run (`dispatch_of`), and what Clang runs that no cursor shows: a default argument of a call, wherever the call stands, a default member initializer of an object a declaration, a list or a constructor initializes, and the destruction of an object or temporary whose class's destructor may throw by its specification or its members' and bases' (`throwing_sites`, `destruction_may_throw` in `clang/src/destructions.cpp`). A block is read closed: each statement and expression in it is one of a fixed list this implementation reads, each either unable to raise an exception of its own or a site above (`read_construct`), or it is a site itself, named by what it is, so a `delete` of a class object, a range-based `for`, a structured binding, a lambda and a `try` block are sites, whatever they run; and the initialization of an object is a site unless its class is plain, having no constructor or destructor the program provides or inherits, declaring no constructor template and having only plain or scalar members and bases, a closure's captures counting as its members (`plain_object`). A class's members, bases, constructors and destructor are read through Clang's type, as instantiated, since a specialization of a class template shows no member cursor of its own, and a destructor's specification as Clang resolved it (`parts_of`, `special_members`). A value of a class that converts by a function of its own or a base's, or a template of one, is a site, since a conversion a braced list applies to an element stands in no cursor (`converts`), and so is a use of a `thread_local` declared outside any function, by name or as a member, whose initialization is dynamic or not shown in this unit, a variable template's specialization or one another unit defines, which runs on that use and, as Clang compiles it, may end it by an exception (`initialized_on_use`). A `delete` of a scalar runs only a deallocation function, which does not throw. None is recorded for what may leave a function declared not to throw or a destructor, which an exception ends through std::terminate rather than leaves (TCB-OBJ-012, TCB-EXCEPT-003). Regressions: `negative_unsafe_exits_adversarial`, `e2e_unsafe_exits_adversarial`; mutation entries `unsafe-binding-named`, `unsafe-throw-while-alive`, `unsafe-throwing-recorded`, `unsafe-throwing-fixpoint`, `unsafe-throwing-constructor`, `unsafe-throwing-terminates`, `exposed-new`, `throwing-dynamic-cast`, `throwing-typeid`, `throwing-dispatch-overrides`, `throwing-default-arguments`, `throwing-member-initializers`, `throwing-destruction`, `unread-closed-allowlist`, `unread-scalar-delete`, `unread-plain-initialization`, `unread-constructor-template`, `unread-closed-at-marker`, `unread-instantiated-fields`, `unread-instantiated-bases`, `unread-provided-member`, `unread-destructor-specification`, `unread-converts`, `unread-converts-template`, `unread-converts-base`, `unread-thread-local`, `unread-thread-local-literal`, `unread-thread-local-member` and `unread-thread-local-definition`. The trust closure attributes each block to the contract whose body holds it and, to a fixed point over verified calls, to every contract calling that one; the report lists each such contract, and each path or case claim of such a body, with every block it rests on, and counts none of them assumption-free (TCB-REPORT-005, TCB-REPORT-006). None of this adds a kernel rule, axiom or logical assumption: an unsafe block makes fewer facts available, never more.

A direct declaration in the block that initializes an integer from a
single read of another integer of the same type copies only the value
(`unsafe_storage_names`). This use alone gives the block no address.
Reference binding, a write in the initializer or a separate use of the
same name still counts toward the storage the block may change.

**[TCB-UNSAFE-004]** An unsafe block is not trusted to respect the signature of the function that holds it, nor to keep to what that function is handed. A block may write through a `const` access path its function was given, for instance by `const_cast`, grow a container a `const` reference designates, write a global a reference of the caller names, and write through an address unsafe code kept before. So a caller models a call to a function that may run such a block -- one whose body holds an unsafe block, one that calls such a function, to a fixed point over the calls its unit defines, and one of another unit whose verification interface records its contract resting on an unsafe block -- as writing every reference, pointer and view it hands over, whatever their constness: the storage each designates takes the post-state the callee's contract describes, and a temporary bound to a reference parameter is described at a value nothing states; every element of a container handed by a view of `const` elements is unknown after the call; a container handed by any reference may be reallocated by it, so an element of it handed beside it is refused (`STDMODEL-016`), and so is a container of refined elements handed by any reference or view, whose content invariant the block could break (`STDMODEL-020`). What a call hands over is followed where the call stands as a statement, an initializer or an assignment of its own, so a call that hands storage to such a function anywhere else -- nested in a larger expression, a condition, a default argument -- is refused.

Beside what it hands over, such a call changes what an unsafe block of the caller would change at that point, and one function decides both (`unsafe_effect` in `clang/src/unsafe_calls.cpp`): every place unsafe code reaches there takes a version no earlier fact describes and no refinement restricts, a container a new storage generation, and the path loses the capabilities of its contract, so a later call that owes one is refused (`SPEC.md` VERIFIED-043). The callee's postcondition is supposed after that. It is so wherever a call runs: as a statement, inside an expression, in a condition, a loop, a default argument or a default member initializer, in a closure, and as a constructor, an operator, a conversion or the destructor of a local, a member or a temporary. C++ does not order a call inside a full-expression against the rest of it, so each read of a place the call reaches is a value of its own there, but for the operands C++ evaluates before the innermost call (`begin_unordered`). A call that stands where its unsafe code is not followed is refused by name (`unsafe_call_refusal`), so a way to run one that the lowering forgot fails closed.

Unsafe code may hold the address of more than the blocks of a body name. An object is reached, by every later block and every later such call on the path, once it, a part of it or a view of it was handed by reference, pointer or view, or as the object of a constructor, an operator or a member function, to a function that may run unsafe code (`keep_handed`). So is what a reference handed on names, the copy a structured binding makes once one of its names is handed on, what a closure hands on, an object such a function returned, which C++ may make in place of the variable whose address was kept ([class.copy.elision]), a container moved from one that is held, and, from entry on, each class object a function takes by value, which the caller's unsafe code may hold in the same way. An element of a container, and a pointer, an iterator or a view the container yields, give no way back to it: its elements are reached and its length stays. A destructor behind a `return` whose unsafe code may hold the returned object leaves nothing known of its value.

Which functions may run unsafe code is correspondence TCB (`UnsafeEffects` in `clang/src/unsafe_effects.cpp`): one that holds a block; one that runs such a function by a call, an override, a destructor, a default argument or a default member initializer, to a fixed point over what its unit defines; and one without a body in the unit, unless an imported interface records that its contract rests on no block. The interface records it reads are artifact TCB (31.1). Where a claim fails that reads a place unsafe code may have changed, a note names the call or block and the block it rests on (`lost_facts` in `compiler/obligations/src/status.cpp`); the note is no part of the claim. Regressions: `negative_unsafe_callees`, `negative_unsafe_reach`; mutation entries `unsafe-callee-writes-const-references`, `unsafe-callee-through-calls`, `unsafe-callee-from-interface`, `unsafe-callee-temporary-post-state`, `unsafe-callee-call-sequenced`, `unsafe-callee-default-argument-sequenced`, `unsafe-call-effect`, `unsafe-call-in-an-expression`, `unsafe-call-beside-a-read`, `unsafe-call-in-a-loop`, `unsafe-call-in-an-earlier-round`, `unsafe-call-before-a-handler`, `unsafe-call-in-a-thrown-value`, `unsafe-call-by-a-destructor`, `unsafe-call-by-a-default-argument`, `unsafe-call-behind-a-return`, `unsafe-call-beside-a-constructor`, `unsafe-call-ends-capability`, `unsafe-call-cause-told`, `unsafe-call-keeps-handed`, `unsafe-call-keeps-object`, `unsafe-call-keeps-destroyed`, `unsafe-call-keeps-made`, `unsafe-call-keeps-moved`, `unsafe-call-keeps-elements`, `unsafe-call-keeps-elements-alone`, `unsafe-call-keeps-named-part`, `unsafe-returned-object-held`, `unsafe-moved-container-held`, `unsafe-class-parameter-held`, `unsafe-unmodeled-parameter-held`, `unsafe-constant-object-kept`, `unsafe-mutable-member-written` and `unsafe-local-made-anew`.

## 26.2 Unverified code

**[TCB-UNVERIFIED-001]** Ordinary unverified C++ may execute normally but cannot contribute formal facts unless those facts are established by an explicit boundary mechanism defined by `SPEC.md`.

**[TCB-UNVERIFIED-002]** An unverified callee without a checked effect summary MUST be conservatively modeled for mutation and other proof-relevant effects.

## 26.3 Runtime validation

**[TCB-RUNTIMECHK-001]** Runtime validation is ordinary runtime behavior, not proof-kernel execution.

**[TCB-RUNTIMECHK-002]** A fact derived after a successful validation, or on the branch an ordinary condition selects, is valid only on executions/paths where that validation or condition has succeeded according to C++ semantics, and only for the logical version of the value it tested (`SPEC.md` RUNTIMECHECK-011, RUNTIMECHECK-012).

**[TCB-RUNTIMECHK-003]** The runtime check itself remains part of the executable; erasure MUST NOT remove it merely because proof facts were derived from its successful branch. A validation expression lowers to a call of its refinement's validator and is never erased (`SPEC.md` RUNTIMECHECK-021, ERASE-012).

**[TCB-RUNTIMECHK-004]** A runtime assertion that may terminate the program is not automatically a universal theorem.

**[TCB-RUNTIMECHK-005]** Only a validation expression the program writes is a runtime validation site. A refinement crossing whose membership the kernel accepts evidence for under its complete path context, the outcomes of ordinary conditions included, is established statically and reported `PROVEN`, with no site and no runtime code of C++L's; a crossing the kernel does not accept evidence for is refused. The verifier MUST NOT turn an unproven crossing into a site, and MUST NOT insert, assume or report a runtime check the program did not write (`SPEC.md` RUNTIMECHECK-010, RUNTIMECHECK-013). Each site is reported `RUNTIME-CHECKED` with every claim resting on it (RUNTIMECHECK-014). A site is not a trusted assumption, and a claim resting on one MUST NOT be reported as resting on nothing.

**[TCB-RUNTIMECHK-006]** A claim resting on a validation site is proven relative to the specified semantics of the validation (`SPEC.md` RUNTIMECHECK-018): `true` exactly when the refinement's predicate holds of the value tested. That the emitted validator computes exactly that predicate, on the value the site tested, and that the site's call of it survives into the executable, is part of the correspondence trusted computing base, like the rest of erasure (§9, TCB-ERASE-*). It is not a trusted assumption: nothing is supposed that the program does not test.

In this implementation (RFC 0021) the recognizer finds every expression spelled `validate<R>(e)` over the whole unit, refuses one outside the body of a verified function, in a loop clause or unsafe block, or naming anything but one refinement type without indices, and records the rest (`compiler/frontend/src/recognizer_settle.cpp`). Projection gives the analysis text the refinement's own probe, `__cppl_refinement_N`, in the validation's place, so the bridge reads it as a call marked a validation; and gives the runtime text a call of `__cppl_v_R`, a function the refinement's declaration lowers to beside its alias whose body is the predicate as written; its name is a character shorter than `validate<R>`, and a space after it keeps the argument list in its column (`SPEC.md` `ERASE-018`) (`compiler/frontend/src/projection.cpp` `canonical_lowering`, `lowered_validation`). The erasure checker recomputes both lowerings and compares them with the text compiled (`compiler/erasure/src/erase.cpp`). A refinement whose predicate is a formal proposition, or evaluates an operation C++ defines only under a condition on its operands, has no validator (`compiler/obligations/src/generate.cpp` `unvalidatable`). The body walker models a validation as a call of a function whose postcondition is `result ==> P(argument)`, supposed like a verified callee's (`compiler/obligations/src/contracts_evaluation.cpp` `validation_test`), and records the site; on the path where the result is `true`, the fact follows from that postcondition by ordinary kernel reasoning, and on the other nothing does. No crossing is classified and no condition is set aside: every crossing's obligation is stated under its whole path, and the kernel's acceptance of it is what decides whether the program verifies. `close_trust` attributes the sites to the contract whose body holds them and, to a fixed point over verified calls, to every contract calling it, and to the path and case claims of those bodies, exactly as it attributes unsafe blocks (`compiler/obligations/src/trust.cpp`).

For each validation, Clang resolves both the written type name and the
unqualified validator call in the scope of the expression. Their physical
declaration locations must match the alias and validator of the same
refinement. The lookup pass supplies no proof facts. In the analysis AST the
bridge checks the probe declaration, the call site and the operand's type
before implicit conversion. It matches each written validation against
Clang's operands for RUNTIMECHECK-019, including the distinction between
a loop condition and its increment. The erasure checker independently matches the
callee tokens and the complete parenthesized argument list. A displayed
source coordinate alone cannot identify a dependency across contracts.
For a build replay the recorder states where the refinement type of each
validation is declared. The formal check requires that a declaration of the
name the validation writes stands there and provides the validator. That C++
lookup reaches this declaration, and not one of the same name in another
scope, rests on the comparison with Clang above and is not proven.

TCB delta: no kernel rule, axiom or assumption. Correspondence TCB: the validator's lowering and the site's call of it (TCB-RUNTIMECHK-006), checked by the erasure checker's recomputation; the validation's postcondition, which states over the value tested the predicate the validator evaluates. Reporting TCB: the recognizer's record of every site, and the attribution fixed point (TCB-REPORT-006). Artifact TCB: the interface's `runtime` category (§31.1).

---

# 27. Foreign code and external systems

Foreign code includes C, C++, Objective-C++, assembly, JNI, N-API, OS APIs, device drivers, GPU APIs, dynamically loaded code and any component whose semantics are not internally established by C++L verification.

**[TCB-FFI-001]** Foreign code MUST NOT be treated as verified merely because it has a C++ declaration.

**[TCB-FFI-002]** Formal facts about foreign behavior require one of:

```text
checked verification of the foreign implementation under an accepted model
explicit trusted Law / trusted interface assumption
ordinary runtime validation that establishes a path-local fact
another independently validated proof artifact
```

**[TCB-FFI-003]** A verified wrapper does not prove the wrapped foreign implementation correct. If the wrapper relies on an unverified external contract, that contract remains in the trust closure.

**[TCB-FFI-004]** ABI, calling convention, ownership, lifetime, thread-safety, callback and error/exception behavior required by a foreign interface are part of the correspondence/runtime trust chain.

Native C compilation supplies no C++L verification interface, proof
evidence or trust report. Erasing a header checks the declarations in
the language modes that read it. Its use by a native caller establishes
no precondition. In the C interoperability tests
the caller owns the buffer and callback context for the duration of the
call. The callback may inspect the supplied sample only while it runs.
These lifetime rules, the absence of exceptions across the boundary
and the native implementations remain unchecked. A contract on a checked
definition and an `UNVERIFIED` native entry can coexist.

The Objective-C++ profile adds no axiom, kernel rule or model for
message dispatch, ARC or native callers. Text and JSON reports derive the
unit list from the driver's effective input languages. Even with an empty
boundary scan, the JSON `objective_cpp` object records Objective-C and
other functions as `UNVERIFIED`. Each checked claim retains its own
dependencies. ELF library binding covers the linked implementation.
For a shared library, the identity of the implementation loaded at runtime
remains an explicit assumption (Annex L.5 of `SPEC.md`).

The Linux JNI and Node-API paths use that same boundary. The runtime
supplies valid handles on the invoking thread. Native glue is responsible
for their scope, pending exceptions, argument validation and conversion
before passing scalars to checked definitions. No claim covers the VM,
the glue or the foreign caller. The examples retain no handles and share
no state between callbacks. A WebAssembly host likewise owns its imports
and can throw or trap. An unsafe import can supply an arbitrary scalar on
normal return. A range proved by subsequent branches still carries the
unsafe dependency.

The driver binds C++ and Objective-C++ interface identities to Clang's
effective RTTI feature. Disabled RTTI has a distinct language identity.
For WebAssembly it checks the driver's bit widths and byte sizes for
int, long, size_t, ptrdiff_t and pointers, the widths of intptr_t and
uintptr_t, and the eight-bit byte against the effective wasm32 or wasm64
target (TCB-CLANG-006). The target ABI, libclang,
linker and embedder remain runtime dependencies. The interface version
for verification semantics and the verifier digest reject older evidence.

Starting with `cppl-verification-25`, the driver also asks Clang whether
C++ exceptions are enabled. Interfaces and trust reports record that
feature independently of RTTI. An unknown probe result stops verification.
Changing either feature invalidates imports even when the target triple
and standard match (TCB-XTU-008, COMPAT-EXC-001). The driver remains
responsible for this correspondence. No kernel rule or axiom changes.

Starting with `cppl-verification-26`, the Clang bridge rejects GNU
`asm goto` and Microsoft assembly in an unsafe block on a checked path
because it cannot enumerate their control transfers. An unversioned
parameter named by opaque GNU assembly may be rebound. The block is
refused in that case. The ordinary unsafe storage and capability rules
apply to other operands and to OS calls (TCB-UNSAFE-002). They rely on
the native ABI, valid operand and clobber declarations and ordinary
defined execution. They establish no facts about instructions, OS state,
buffer contents, success, blocking or interference. An unsafe dependency
remains visible even when the wrapper checks the result.

The [FFI contract check](../tools/cppl-vir/README.md#check-an-ffi-contract)
extends the correspondence and reporting TCB of native source replay.
It relies on Clang's canonical signature snapshot, symbol resolution,
the scalar adapter and the complete request comparison. The compiler
and target, generated object, optional library and loader retain the
trust boundaries of the existing binding check. The request names the
contract to check. Only the normal kernel replay can establish the
model's obligations. No axiom, imported summary or caller precondition
is supplied by the request. Its digest identifies content and does not
authenticate a producer. The caller, source correspondence and loaded
implementation remain `UNVERIFIED` (TCB-FFI-001 through TCB-FFI-004).

## 27.1 Environment assumptions

Operating-system, hardware, device, protocol and deployment guarantees MAY appear as explicit trusted assumptions or compatibility/environment assumptions, but MUST NOT disappear from auditability when a theorem depends on them.

---

# 28. Standard library and modeled libraries

A formal model of a library abstraction is a correspondence claim between public library semantics and the runtime implementation used by the executable.

**[TCB-LIB-001]** A library model MUST identify the semantic entity it models by resolved identity, not merely by textual type or function name.

**Resolved identity, as implemented.** The Clang bridge takes a declaration to be the standard library's when its canonical declaration's enclosing scopes, read through inline namespaces and through linkage specifications, end in a namespace `std` whose own enclosing scope is the translation unit. A linkage specification is read through because it declares what it holds into the scope enclosing it (C++ [dcl.link]): libstdc++'s `<cmath>` first declares `std::char_traits` inside an `extern "C++"` block, and that first declaration is the canonical one wherever `<string>` is included after it. A namespace named `std` that any other namespace encloses, inside a linkage specification or not, is a namespace of the program and its templates are not modeled (`clang/src/cursors.cpp` `enclosing_scope`; `e2e_include_orders`, `negative_include_orders`). A class, a function or a member is then taken for the library's only where the implementation gives the definition in use, which is read by the rule of TCB-SOURCE-010 from the names C++ keeps for the implementation (`clang/src/implementation_entities.cpp` `library_entity`): an instantiation is judged by the definition it is made from, one that the program names (`template class std::vector<T>;`) as any other, and a specialization written out by what its arguments and its parameters name. A class that the program or a third party's header defines or specializes in `std`, and a function that one of them adds there, have no model (`negative_own_specializations`, `negative_third_party_headers`, `negative_taken_symbols`). A unit that specializes one function or one member of the library's is refused, since the library's other functions call it (`SPEC.md` DECLCOVER-031; `clang/src/symbol_refusals.cpp` `replaces_library_function`); a `std::swap` of a class or an enumeration is looked for where a model exchanges two values.

**[TCB-LIB-002]** A model MUST NOT depend on private object layout or implementation details unless those details are explicitly part of the selected compatibility contract.

**[TCB-LIB-003]** If correctness of the model-to-runtime correspondence is assumed rather than verified, that dependency is part of the runtime/correspondence trust chain and MUST be reportable at the appropriate granularity.

**[TCB-LIB-004]** Library version/configuration differences that can change modeled semantics MUST participate in artifact/cache identity and compatibility checks.

**[TCB-LIB-005]** A library abstraction that performs hidden allocation, invalidation, aliasing, synchronization, exception propagation or callback execution MUST expose those proof-relevant effects through its model.

## 28.1 The verified sequence models

This implementation models `std::array`, `std::vector`, `std::basic_string<char>` and dynamic-extent `std::span` for verified code (`SPEC.md` J.17, RFC 0020). Nothing of libc++ or libstdc++ is verified. What is believed about them is listed here in full, and every claim that rests on it says so.

**[TCB-LIB-006]** The **library summaries** of `SPEC.md` STDMODEL-013 are trusted assumptions about the library the program runs with. A failed allocation can invoke a handler and then succeed on retry. Where the unit references `std::set_new_handler`, the bridge refuses sequence growth, reserve, copy assignment and allocating local construction because the summaries cannot account for writes by that handler (`clang/src/sequence_statements.cpp`, UNSAFE-005).
When comparing source definitions for a link or an interface, the driver
also checks references in generated code, including internal initializers.
At a validated link it inspects both definitions and imports in the native
inputs (TCB-BIND-002). It refuses a visible setter symbol even when the
handler might never run. The summaries still assume no interfering callback
from unchecked libraries, code loaded at run time or a link outside these
checks (TCB-BIND-004).

The summaries are stated once, in `compiler/obligations/src/library.cpp`, as kernel propositions over the one observation each sequence's abstract value has, its length:

```text
construction      length == 0 | k | n | n | literal's characters before its first null
copy              length(copy) == length(source)
move              length(result) == length(source before); source afterwards: nothing
span of v         length(span) == length(v)
push_back, s += c length' == length + 1  and  length < length'
pop_back          requires length != 0;  length' == length - 1  and  length' < length
clear             length' == 0
reserve           length' == length
append, s += t    length' == length + length(t), length <= length', length(t) <= length'
assignment        length' == length(source)
data              nothing
```

A summary is supposed at the call exactly as a verified callee's postcondition is, and only on the call's normal return; its precondition is an ordinary obligation. That each summary holds of a conforming library, and that the library conforms, is assumed.

The correspondence in `clang/src/sequence_statements.cpp` includes the
resolved string count and character overload. Both arguments are evaluated
even at count zero. A verified call returning a vector or string initializes
a fresh owner through the ordinary call obligations and effects. The length
can follow from the contract. No element facts or refinement transfer from
the result. Assignment requires owners the common alias check keeps apart.

On normal return from a scalar push, the new element occupies the old
length. The bridge records a constant length for an empty or listed local,
after a clear, and after a push from a known length. It checks the owner's
version after argument evaluation. A mismatch discards the insertion index.
The new element place belongs to the post-call generation and reads the
argument captured before the call. Its refinement is owed at that capture.
Earlier places and references remain invalid. A subscript still owes its
bound. The proof depends on the library model (STDMODEL-018).
These cases use the existing summaries and kernel rules (STDMODEL-013,
STDMODEL-021, STDMODEL-023, STDMODEL-027).

Some library headers declare the size type using `decltype(sizeof(int))`.
The alias walk in `clang/src/refinements.cpp` uses Clang's single direct
built-in size or alignment expression and its matching unsigned result
type to recognize that form. A call returning the same native type can
hide a refinement and still fails closed (`negative_containers`).

**[TCB-LIB-007]** The **observations** are correspondence assumptions: that `size()` and `length()` return the length the summaries speak of, that `empty()` is `size() == 0`, that `std::array<T, N>::size()` is `N`, and that `operator[](i)` with `i < size()` designates a live element `i` of the storage the container owns or the span views, of the element type, with no other effect. A span constructed from a whole `std::array` object is assumed to view exactly that array's `N` elements in order and nothing else, so its size is `N` and its element `i` is the array's (`SPEC.md` STDMODEL-031); which uses of such a span are followed is correspondence TCB in `clang/src/sequences.cpp` (`viewed_array`, `unmodeled_array_view_use`). The bound itself is proved by the kernel, never assumed (`TCB-CAP-007`).

For `std::array<T, 0>` the bridge binds an empty product with no element
places (STDMODEL-011). It checks the scalar element domain even when the
component walk is empty. A call initializing the object is still evaluated.
Two settled values of this type compare equal without an element comparison.
These are trusted correspondences with the standard library. No kernel rule
or assumption is added. Both `container_array_empty.cpp` fixtures exercise
the boundary.

For a clause selecting an array member of the implicit object, the bridge
maps each fixed position to the corresponding receiver parameter. A symbolic
selection uses those parameters in position order. This extends the trusted
correspondence between Clang places and logical values (CLASS-008). The
entry rewrite visits both the index and its extent. An embedded subscript
owes a kernel-checked bound on its evaluation path even when a singleton
product projects to the same term for every index. No new axiom, library
summary or kernel rule is used. The `container_array_member.cpp` fixtures
exercise the mapping, guards and entry state. An earlier contract could
omit an embedded bound. The verification semantics advances to
`cppl-verification-16` to invalidate those interfaces and proof caches.

**[TCB-LIB-008]** The **generation rules** of `SPEC.md` STDMODEL-015 are correspondence TCB, in `clang/src/aliasing.cpp`, `clang/src/access.cpp`, `clang/src/sequence_statements.cpp` and `clang/src/calls.cpp`: which operations establish a new storage generation, that an element place is matched only at the generation it was formed at, and that a span local or element reference used at another generation is refused. The model assumes, conservatively, that every mutator may reallocate: no capacity is modeled, and no operation is assumed to keep `data()` stable, small-string storage included. What it does assume is the C++ object model's disjointness of live objects: a write to a scalar element, local or referent never reaches a container object's own storage, so it leaves every container's length alone (RFC 0020 §3).

**[TCB-LIB-009]** The capability a contract states over a span or pointer parameter includes, as a precondition the caller owes, that the storage it designates is not element storage of a sequence the function reaches by value or by mutable reference (`SPEC.md` STDMODEL-016). A verified caller discharges it structurally at the call; an unverified caller is trusted to meet it, as it is trusted to meet every other precondition. Reading an `expects` clause that conjoins capabilities with predicates apart, the capabilities on their channel and the predicates as preconditions, is correspondence TCB (`split_conjunction` in `clang/src/formal.cpp`, `elaborate_contract` in `compiler/elaboration/src/elaborate_contracts.cpp`); every other clause that conjoins them is refused whole.

The library observations in TCB-LIB-007 include the identity of
`front()` with element zero and `back()` with the last element on a
nonempty sequence. The bridge checks constant extents and the kernel
checks dynamic bounds. For an owning string the model relies on the
library guarantee that reading the character at the current length
gives zero. The bridge checks the root and version and never derives
a writable or escapable place from that observation (STDMODEL-012).

A by-value `std::string_view` follows the same correspondence boundary.
The model relies on standard size and character observations, with a
separate model identity in the report. The caller must supply live,
initialized characters for a read. Copying a view preserves the same
backing storage. No view supplies its own permission (RFC 0072).

For subranges, the caller owes valid storage for the view's extent
(VERIFIED-049). The bridge checks parameter identity and revocation.
The kernel checks the requested count against the length. The library
model supplies the length of the resulting prefix or suffix. Neither
this length nor a range grant implies initialization or element access.
The model relies on prefix removal advancing only the receiving view
without changing the borrowed storage (STDMODEL-029).

Passing a view as a span of const elements preserves the original
parameter or local place in `clang/src/sequences.cpp`. Both the obligation
generator and the coverage audit require the caller's grant for a parameter.
The bridge refuses `data()` on an unnamed span whose storage it cannot
track through the call. A qualification conversion grants no access.

**[TCB-LIB-010]** Every claim resting on a verified function whose contract, body or callees use a modeled sequence is reported under `Library-model-dependent claims` with each model it rests on, and is never counted assumption-free (`SPEC.md` STDMODEL-018). The closure is computed with the trusted-law and unsafe closures, over the same call edges, in `compiler/obligations/src/trust.cpp`. It crosses translation units through the same mechanism as a trusted law: a verification interface (§31) records with each contract, as `model` items beside its premises, every model its proof rested on, whether its declaration, its body or a callee used it, and a unit that imports the contract carries them into its own closure, its report and its own interface (`exported_contracts` in `compiler/obligations/src/interface.cpp`). The interface format names no model: each is an identity the producing compiler gives it and a name to report, so the format grows nothing when a model is added. A model is not re-affirmed where it is imported, as an imported trusted law is not; the record's identity covers its models, so a record whose models changed is a different record (TCB-XTU-009). An interface of format version 1, written before models were recorded, is refused whole rather than read as resting on none.

**[TCB-LIB-011]** A refined element type is a content invariant of one `vector` local's storage (`SPEC.md` STDMODEL-020), not a property of the specialization. That every element of such a local satisfies the predicate is established, never assumed: each crossing into an element place owes it, a copy or move owes it of every source element, and whatever could put an unchecked value there -- a callee holding the container by mutable reference, a writable span or data pointer, an unsafe block -- is refused or makes a later read supply nothing. A refinement written as the element type of a parameter, a result, a span or a `std::array` states no invariant and is refused rather than read as the base type.

TCB delta of the subset: kernel rules 0, axioms 0, term formers 0; trusted assumptions: the summaries and observations above; correspondence: recognition, the place and generation model, span liveness, the call-site disjointness check, the content invariant's crossings and refusals, and the split of a conjoined `expects` clause.

## 28.2 The case-analysis models

This implementation lets verified code operate on `std::optional<T>`, `std::variant<Ts...>` and `std::expected<T, E>` (`SPEC.md` J.3-J.5, STDMODEL-003 to STDMODEL-005) whose payloads are scalars (integers, floating values, `bool` and enumerations), or structs, arrays or values of these three types made of such payloads; `std::expected<void, E>` holds no value. A value of one of them is one modeled value whose projection 0 is its state and each later projection a payload, the signature the case-analysis providers split on (§19.1). Nothing of the library is verified; what is believed about it is listed here, and every claim that rests on it says so.

**[TCB-LIB-012]** The **access summaries** are trusted assumptions, stated once in `compiler/obligations/src/library.cpp` (`Get`) as kernel propositions over that signature:

```text
*o, o.value()                   requires state(o) == 1;  result == payload1(o)
*e, e.value()                   requires state(e) == 1;  result == payload1(e)
e.error()                       requires state(e) == 0;  result == payload2(e)
std::get<i>(v), std::get<T>(v)  requires index(v) == i;  result == payload(i+1)(v)
o.value_or(x), e.value_or(x)    state is 1 and result == payload1, or state is not 1 and result == x
e.error_or(x)                   state is 0 and result == payload2, or state is not 0 and result == x
```

`o->m` is the member `m` of `*o` and owes what `*o` owes.

The precondition is an ordinary obligation where the path reads the payload, so neither the undefined behavior of `*o` nor the exception `value()`, `error()` or `std::get` throws without its state is reachable from a verified body. A struct payload is stated member by member: `result == payload1(o)` is the conjunction of one equality per scalar member, at any depth of nesting -- of a floating member, that both are the same datum, which C++'s `==` does not say of a NaN or of the two zeros -- so no equality of two struct values is ever supposed and the kernel gains no rule. A struct payload is modeled only where every member is itself a modeled payload, no copy or move of it at any depth runs code of the program's (TCB-AGGREGATE-002) and no destructor of the program's runs on it (`clang/src/sum_types.cpp`); any other payload is refused where it is read.

A payload read in a contract clause, a loop invariant or a refinement predicate is the projection `payload_k(o)` of the value the clause reads, with no summary call; its precondition is owed as a definedness obligation of the clause (`SPEC.md` ARITH-010, SPECEXPR-002): `state(o) == k` must hold where the clause evaluates the read, under the operands of `==>`, `&&`, `||` and `?:` that guard it. So `result.has_value() ==> (*result).units == u` is provable where the path established the value it returns, and `(*result).units == u` on a path that may return an empty optional is not (`compiler/obligations/src/definedness.cpp`, `PayloadState`). The clause's claim rests on the case-analysis model as a body's read does. A `pure` function's body is a total definition owing nothing (ARITH-011), so a payload read in one is refused as before.

**[TCB-LIB-013]** The **state observations** extend the representation correspondence of §19.1: `has_value()` and the contextual conversion to `bool` of an optional or an expected are its state, `index()` is a variant's, and `std::holds_alternative<T>(v)` is `index(v) == i` for the one alternative `i` of type `T`. Each is recognized by Clang's resolved declaration in namespace `std` and the canonical type it operates on (`clang/src/sum_types.cpp`), never by a spelling. An alternative named by type is found by canonical type identity, and one whose type the alternatives repeat is refused rather than guessed. `valueless_by_exception()` is `index() == std::variant_npos`. A comparison is stated over the state and the payloads: with `std::nullopt` it reads the state alone; with a payload or a `std::unexpected(e)` it is true exactly where that payload is held and equal (`HoldsValue`); with another value of the type, exactly where both hold the same payload and it is equal, or neither holds one (`SameValue`); and `!=` is its negation. The comparison of a scalar payload uses built-in integer, Boolean or floating equality. Enumerations with a program comparison are refused. Only a state observation alone can avoid a payload dependency.

The bridge also recognizes `optional::has_value()` and `optional::reset()`
when the library exposes an inherited method. It checks the original
receiver's canonical optional specialization before Clang's implicit base
conversion and requires a system declaration in the library. It makes
no assumption about the base's fields or their layout. The positive
and negative `standard_library` suites exercise this path with libc++.

For a floating payload, equality uses `FEq`. The two zeros compare equal and
a NaN compares unequal even to itself. Copying continues to preserve the
datum under TCB-LIB-012. A floating fallback in a clause is selected at the
Boolean comparison or classification that consumes it. Evaluating the
fallback argument owes its definedness on both paths. Equality between
values of the same sum type may recursively compare standard pairs, tuples,
arrays and sums of built-in scalars. Product equality examines every
component. Sum equality first compares states and examines only a held
payload. This correspondence assumes the library uses those comparisons
without calling user code. The bridge excludes user records and enumerations
from nested comparisons. The compiler records nested model dependencies.

Under STDMODEL-004, `sum_recognition.cpp` retains cv-qualification in the
canonical alternative type for `get<T>`, `holds_alternative<T>`,
`in_place_type<T>` and the reference returned by `emplace`. For a repeated
type the bridge requires the resolved indexed member, one constant index
within the alternative list and agreement with the returned reference's
pointee. Each index has its own payload projection. This extends trusted
source correspondence without adding a library assumption or kernel rule.
`cppl-verification-17` invalidates results that could confuse `T` and
`const T`. The sum operation suites cover these distinctions.

For destruction of a member, the Clang bridge relies on [variant.dtor].
A standard `std::variant` whose alternatives all have trivial destructors
has a trivial destructor. `scalar_variant` in `clang/src/types.cpp` checks
the resolved library definition in a system header and requires every
alternative to be a modeled built-in scalar. This avoids inferring effects
from the library's internal bases. A class alternative still goes through
the ordinary destruction checks (TCB-OBJ-012). This changes the trusted
source correspondence only. No kernel rule, axiom or assumption is added.
Covered by `sum_members.cpp`, `negative_struct_values` and the mutation
`variant-destructor-all-alternatives`.

**[TCB-LIB-014]** The **construction and write summaries** are trusted assumptions, stated as `Emplace` and `Reset`:

```text
emplace of x at payload k   state(result) == state_k  and  payload_k(result) == x
reset                        state(result) == 0                (std::optional only)
store of x into payload k    requires state(o) == state_k;
                             state(result) == state_k  and  payload_k(result) == x
```

`state_k` is 1 for an optional's or an expected's value, 0 for an expected's error and `k - 1` for a variant's alternative. A struct payload is stated member by member as for `Get`. They state a construction from a payload, from a braced list of a struct payload's members (`return T{a, b};` for a `std::optional<T>`, each member formed and owing its refinement as a local's would, TCB-AGGREGATE-001), from `std::nullopt`, from `std::unexpected(e)` or from nothing (an empty optional; a variant's first alternative and an expected's value, each value-initialized, which for a scalar is zero); an assignment of a payload, of `std::nullopt` or of `std::unexpected(e)`; a construction in place (`std::in_place`, `std::in_place_index`, `std::in_place_type`, `std::unexpect`, `std::make_optional`) and `emplace`, from one value, or from one value for each member of an aggregate that states no refinement; and `reset()`. `Store` states a write of the payload held, `*o = e`, `++*o`, `o->m = e` or `std::get<i>(v) = e` (`clang/src/payload_writes.cpp`): the write of a member stores the payload with that member changed and the others as they were. A variant's converting construction or assignment is modeled only from exactly one alternative's type, which overload resolution selects by an identity conversion (C++ [variant.ctor], [variant.assign]); a payload given at another type is a conversion and is refused. A converting construction, assignment and `emplace` of an optional or an expected from a value of another integer type store that value converted as initializing the payload from it converts it (C++ [optional.ctor], [optional.assign], [expected.object.cons], [expected.object.assign]): the integral conversion of SPEC.md ARITH-008, lowered as any other is (`clang/src/sum_types.cpp`), so one whose target may not hold the value owes that it does; any other conversion of a payload is refused. A copy of a value whose payloads are all modeled is that value, and so is a move: the library moves the payload and leaves the source in the state it had ([optional.ctor], [variant.ctor], [expected.object.cons]), and a payload moved memberwise keeps its value. `swap` of two values gives each the value the other had; it is refused where the program declares a `swap` the library could call for a payload. A call that throws never returns to the path its postcondition is supposed on, so a verified body never continues past a write that left a variant valueless.

A write is a statement of its own, lowered through the one write of tracked storage (`write` in `clang/src/writes.cpp`): the summary's value is the place's new version, so a fact about the payload before it describes only the version it replaced; an alias of the place is invalidated by the common alias model; a loop that may write it carries a new version at its head (`clang/src/write_scan.cpp`); and a verified callee handed it by mutable reference leaves the value its postcondition states. A local, parameter or direct member of one of these types is tracked as one whole place, as a scalar is (`clang/src/declarations.cpp`, `clang/src/body_entry.cpp`, `clang/src/sum_members.cpp`). No reference or pointer into a payload is ever formed: a payload read is a value, a write of it is the whole value's write above, and a reference bound to it, or its use where a callee may write it, is refused where it stands. So are a write into a payload of a payload and a write of one member where the member or an object around it states a refinement. A write whose operand is a temporary, such as a `std::unexpected`, is lowered from inside the cleanup Clang wraps it in (`clang/src/control.cpp`), since each operand it models is a scalar, a modeled struct or a value of its own type with such payloads, whose destruction runs no code of the program's.

Every claim whose body reads or establishes a payload is reported under `Library-model-dependent claims` with the model it rests on and is never counted assumption-free, through the closure of TCB-LIB-010, across translation units included. Each summary's library symbol names its operation and payload projection, so two payloads never share one (`library_symbol` in `clang/src/sequences.cpp`). Regressions: `e2e_sum_type_operations` (accepted, with the trust report and erasure checked, struct payloads and clause reads included) and `negative_sum_type_operations` (each boundary crossed, an unguarded or wrongly guarded clause read, a wrong member, and each unmodeled form); `e2e_library_values` with its twins in `negative_refused_twins`; mutation entries `sum-value-or-held`, `sum-compared-not-held` and `sum-payload-write-scanned`.

TCB delta of the subset: kernel rules 0, axioms 0, term formers 0; trusted assumptions: seven summary forms (get, emplace, reset, value-or, holds-value, same-value, store), each stated at every payload projection of every specialization it is used at, a struct payload member by member; correspondence: the recognition of the operations, a struct payload's memberwise copy, the state observations, the alternative an overload selects, whole-place tracking of locals and parameters, the cleanup of a write's temporary, and the write scan's treatment of these writes. The erasure TCB is unchanged: every operation reaches the runtime program exactly as written, and nothing is checked at run time.

### Product values and comparisons

The bridge recognizes standard pairs, tuples and arrays by the resolved
type. It trusts their component order and that the supported constructors,
`get`, structured bindings and assignments name or initialize precisely
those components (`clang/src/product_types.cpp`, TCB-AGGREGATE-001 and
TCB-AGGREGATE-004). Library layout plays no part. An argument that may
write beside another access with no established order is refused.
For `==` and `!=`, `clang/src/product_comparison.cpp` requires the same
type and builds component comparisons, checking integral promotions
and refusing a user equality on an enumeration. This extends the
correspondence TCB for library operations. It adds no kernel rule, axiom,
term former or independent source of proof. The claim reports its
library dependency (`e2e_library_values`, `negative_library_members`,
`negative_refused_twins`).

For `<`, `>`, `<=` and `>=`, the bridge trusts the standard lexicographic
order of same-type products of built-in integers and Booleans. It
compares a later component only when all earlier components are
equal. For two optionals of the same such scalar type, the disengaged
state precedes an engaged state. The bridge uses the ordinary state
test and guarded Get calls (TCB-LIB-013) for their payloads. Both
operands must be readable without further obligations before the
comparison. The bridge checks the resolved library function and, for
a comparison rewritten through `<=>`, its test against literal zero
and operand order (`clang/src/three_way.cpp`). Complementing a strict
order requires a total order. This path excludes floating values,
enumerations and user-defined comparisons. These are dependencies on
the selected library models in the trust report.

## 28.3 Numeric library functions

This implementation lets a verified body call `std::clamp(v, lo, hi)`, without a comparison, over one standard integer type other than `bool` and the character types of a stated encoding (`SPEC.md` STDOBL-043). Nothing of the library is verified; what is believed about it is listed here, and every claim that rests on it says so.

**[TCB-LIB-015]** The **clamp summary** is a trusted assumption, stated once in `compiler/obligations/src/library.cpp` (`Clamp`) as a kernel proposition at the type `T` the call is resolved at:

```text
std::clamp(v, lo, hi)   requires !(hi < lo)
                        (v < lo and result == lo)
                     or (!(v < lo) and hi < v and result == hi)
                     or (!(v < lo) and !(hi < v) and result == v)
```

It is the Returns element of C++ [alg.clamp] for the overload that compares with `operator<`, read at an integer type, where that operator is the built-in comparison of values. The precondition is an ordinary obligation where the call is evaluated, counted with the call preconditions, so the undefined behavior of bounds out of order ([alg.clamp], [structure.specifications]) is never reached from a verified body. A call in a contract clause, where no obligation can be owed, is refused. The function is recognized by Clang's resolved declaration, never by a spelling: a specialization of the function template `clamp` with three parameters and one type template argument, declared in the translation unit's namespace `std` as TCB-LIB-001 reads it, whose template argument is one of the modeled integer types (`value_call` in `clang/src/library_functions.cpp`). A `clamp` declared anywhere else, the overload taking a comparison, and a clamp over `bool`, a character type of a stated encoding or any other type are not the model, and each is refused as a call to an unverified function is. Every argument is a value of the type the call is resolved at, as overload resolution converted it. The `const T&` the call returns is read as the value it designates where Clang converts it to one, at once, while every bound the call was given is alive; a reference bound to the result is refused, as every reference binding that does not bind a tracked local object is, so a temporary bound it may designate is never read after its end. A call that a modeled clamp's arguments hold is checked for being modeled in turn, and every other library call in the expression is refused by name as before (`clang/src/unmodeled_library.cpp`).

Every claim whose body calls it is reported under `Library-model-dependent claims` as resting on the std::clamp model and is never counted assumption-free, through the closure of TCB-LIB-010, across translation units included (`note_sum_models` in `clang/src/sum_types.cpp`, `known_library_model` in `compiler/obligations/src/interface.cpp`). Regressions: `e2e_clamped_values` (accepted over `int`, `long long` and `unsigned`, at a type named for the call, in a loop condition and nested, with the trust report and erasure checked) and `negative_clamped_values` (bounds not shown ordered, each claim past the summary, each unmodeled form, a reference bound to the result, an unmodeled algorithm in an argument, and a lookalike in a nested namespace `std`); mutation entries `clamp-std-translation-unit` to `clamp-rests-on-model`.

Three more functions are believed in the same way, over the same integer types and under the same rules of recognition (`Min`, `Max` and `Midpoint` in `compiler/obligations/src/library.cpp`):

```text
std::min(a, b, ...)     result is one of the values, and at most each of them
std::max(a, b, ...)     result is one of the values, and at least each of them
std::midpoint(a, b)     result lies between a and b, and is (a + b) / 2
                        computed exactly and rounded towards a
```

They are the Returns elements of C++ [alg.min.max] and [numeric.ops.midpoint] read at an integer type. None has a precondition. `std::min` and `std::max` take two values or one braced list written in the call, of at most 16 values. In a contract or loop clause, where at most four values are taken, each is translated to a comparison and a choice rather than to a call (`compiler/obligations/src/generate_terms.cpp`), and that translation is trusted to say what the summary says. The function's report names the model there too. A Law, a proof, a refinement type and a trusted memory assumption are refused if they call any of these functions, `std::clamp` included, because their reports would not name the model (`refuse_value_function` in `compiler/elaboration/src/elaborate_contracts.cpp`). Regressions: `e2e_library_values` and the twins `least_and_greatest` and `midpoints` of `negative_refused_twins`; mutation entries `least-greatest-bounds`, `least-greatest-in-clause` and `midpoint-bounds`.

For these integer overloads the TCB delta is kernel rules 0, axioms 0, term formers 0; trusted assumptions: four summary forms, each stated at each integer type a call is resolved at; correspondence: the recognition of the function and of the type it is resolved at, and the reading of the reference it returns as its value. The erasure TCB is unchanged: every call reaches the runtime program exactly as written, and nothing is checked at run time.

The `std::gcd` model in TCB-LIB-015 assumes the result specified by
[numeric.ops.gcd] for two arguments of one standard integer type.
The bridge proposes Euclidean remainders as proof operands. The kernel
checks the representability of both signed magnitudes, a positive divisor
and exact remainder at each step, and a final zero. Replacing a pair by
its divisor and remainder preserves its common divisors. The penultimate
magnitude is therefore the result, including zero when both inputs are
zero. The original argument expressions keep their evaluation obligations.
Constant evaluation alone gives no proof. The claim retains the
`std::gcd` dependency, including across translation units.

The `std::swap` and `std::exchange` summaries in TCB-LIB-015 apply
to resolved library instantiations on one nonvolatile standard signed
or unsigned integer type. They assume the two assignments specified by
[utility.swap] or the assignment and return specified by [utility.exchange].
The bridge retains each written argument's entry value as a proof
operand. Each call owes equality of those operands with the original
values before any write. The ordinary call effects give each destination
its new version, sharing it when both designate one place, invalidating
possible aliases and charging refinements at the new values. The second
argument of `exchange` supplies its entry value even when it names the
destination. Neither summary proves arbitrary user-defined move operations.

The numeric summaries extend TCB-LIB-015 to the overloads recognized in
`clang/src/numeric_functions.cpp`. `compiler/obligations/src/numeric_library.cpp`
states classification by `isnan`, `isinf` and `isfinite` using the floating
operations of the core. Finiteness also gives the bounds of the format.
Integer `abs` requires a representable magnitude. Floating `abs` maps
either zero to positive zero, keeps a NaN a NaN and otherwise gives the
nonnegative magnitude. Contract expressions use the classification or
the comparison of magnitudes they state. Floating `min`, `max` and
`clamp` require non-NaN operands. Clamp also requires the lower bound
to be at most the upper. The selected operand retains its value, including
the sign of zero. The bridge relies on Clang for `numeric_limits`,
`INFINITY` and `NAN` under the target options. These are additional
library and translation assumptions with no new kernel rule, axiom
or term former (`e2e_numeric_functions`, `negative_numeric_functions`).

TCB-LIB-015 also covers the calls recognized in
`clang/src/library_predicates.cpp`. The trusted correspondence is to
the public operation Clang resolved. The clause and the body summary use
the same expression in `compiler/obligations/src/computed_library.cpp`.
For the numeric functions and predicates exported by libc++'s `<cmath>`,
the bridge also recognizes declarations in its system namespace
`std::__math`. It checks the canonical declaration, the enclosing
translation-unit `std` and the system origin of any visible definition.

- `cmp_equal`, `cmp_not_equal`, `cmp_less`, `cmp_less_equal`, `cmp_greater`,
  `cmp_greater_equal` and `in_range` compare the exact integer values.
  The last uses the destination type's inclusive machine bounds.
- `isless`, `islessequal`, `isgreater`, `isgreaterequal`, `islessgreater`
  and `isunordered` use the IEC 559 comparisons at one modeled format.
  In particular, `islessgreater` is false on unordered operands.
- The unsigned queries `bit_width`, `bit_floor`, `has_single_bit`, `popcount`,
  `countl_zero`, `countl_one`, `countr_zero` and `countr_one` use the
  operand's full width, including leading zero bits.
- `rotl` and `rotr` reduce the signed count modulo the unsigned operand's
  width. `byteswap` reverses eight-bit bytes in the selected standard
  integer's representation. This uses the supported targets' padding-free
  integers and two's complement representation. For an evaluated
  `bit_ceil(x)` the caller must prove that the least power of two at
  least as large as `x` fits the unsigned result type. Zero gives one.
  The verifier refuses this partial operation in clauses.
- `count`, `equal`, `is_sorted` and `lexicographical_compare` and their
  range counterparts read whole named `std::array` values. So do
  `ranges::contains`, `ranges::starts_with` and `ranges::ends_with`.
  The correspondence includes obtaining the endpoints and using default
  comparisons and identity projections without observable effects.
  The three-iterator equality overload needs sufficient second extent.
  The bridge excludes callbacks, partial ranges, stale iterator variables
  and floating orderings. No fact about an iterator's lifetime survives
  the call. Expansion is limited to 64 elements per array.

These are additional trusted library summaries. They introduce no kernel
rules, axioms or term formers. Erasure preserves the calls and their native
argument evaluations.

## 28.4 The library models of the memory safety profile

RFC 0044 extends the correspondence assumption below to Clang 22's
C++26 mode (`202400L`). Its distinct `c++26` library configuration
uses the same release, ABI, specialization and precondition checks.
Relying on such a row still requires a named assumption. No kernel,
solver or cache authority changes.

The memory safety profile (RFC 0031 4.6) states `std::unique_ptr` with `std::make_unique`, `std::vector`, `std::string`, `std::span`, `std::array` and their contiguous iterators as library models (`SPEC.md` STDOBL-044 to STDOBL-062). None of them is established against libstdc++ or libc++: each is a trusted assumption, which a resource certificate imports as an asserted summary (`SPEC.md` MEM-019; RFC 0031 MSP-053 b) and a verdict resting on it names as conditional. The strict profile refuses them as unproved program-specific premises (MSP-044).

**[TCB-LIB-016]** The **statement table** is a trusted assumption, stated once in `resource/models/src/catalog.cpp` (`statements()`): for each operation, the standard it is declared from, the effect on the storage its object owns or views and on its operand's, from `keeps`, `replaces`, `ends last`, `ends from`, `transfers`, `destroys`, `relinquishes`, `acquires` and `views` (STDOBL-047), its precondition (STDOBL-048), and what holds where its declaration lets an exception out (STDOBL-049). Each row names the standard's wording it restates. That a row restates the standard, and that the library the unit resolves to conforms to it, is assumed; two rows are deliberately more conservative than the standard (no capacity is modeled, so whatever may reallocate is taken to; a vector moved from is taken to have its storage replaced) and so refuse defined programs without admitting any undefined one.

**[TCB-LIB-017]** The **configuration** a model is bound to is read, not assumed (STDOBL-044): the C++ standard from `__cplusplus` and the library from the macros the unit's own standard-library headers define (`resource/models/src/configuration.cpp`). The models are bound to libstdc++ releases 11 to 16 and libc++ releases 16 to 22 on its stable ABI; any other library, release, libstdc++'s debug mode, libstdc++'s pre-C++11 string ABI (copy-on-write strings) or another libc++ ABI is refused by name. Which release the macros name is a correspondence assumption: a unit that defines them itself misleads it, as it would mislead the library. A model's implementation identity names its row, the table's version (`kCatalogVersion`) and the configuration, so a summary asserted under one configuration is never taken for another's, and a change to any row changes every identity. Under a profile the driver reads it for each unit from that unit's own `-E -dM` dump, with the arguments the unit is compiled with (`compiler/driver/src/profile_domain.cpp`, STDOBL-063), and the trust report states it, with the binding component the unit's certificates are checked under, or the refusal; the dump is the driver's own question to the Clang that compiles the unit, so it is the same correspondence assumption as the target and language mode (TCB-CLANG-006).

**[TCB-LIB-018]** The **domain** is scalar elements and the standard's default policies (STDOBL-046). An element of class type would run its own constructor, destructor and assignment from inside the library, which no row states; such a specialization is refused, as are `vector<bool>`, `unique_ptr<T[]>`, custom allocators and deleters, `basic_string` other than `std::string` and a span of a static extent. Recognition of a specialization and of the operation a call makes, by resolved identity, is correspondence TCB of the producer that uses the table (TCB-LIB-001).

**[TCB-LIB-019]** The **summaries** (STDOBL-056 to STDOBL-062; `resource/models/src/summaries.cpp`, `owning.cpp`, `container.cpp`, `view.cpp`) restate each row in the resource calculus for one call, and are trusted as the row is: each is `Asserted`, so a verdict resting on one is conditional and names it (MEM-022), and the strict policy refuses it. They are more conservative than the rows where the calculus cannot say less: a vector's `erase` replaces its storage, `begin`, `end` and `data` owe a nonempty container, a string's characters are never addressed, and every exit a declaration lets an exception out of and no row states leaves the container holding its own storage only. What the summaries add to the TCB beyond the rows is the producer's correspondence: that the key it reads from Clang (the specialization, the operation and its form, the leaf counts, the state each object is held in, whether the declaration may throw) is the call's, and that the pointer it keeps for a container's elements, a unique_ptr's owned object or a span's view is that object's, kept with it through every move and swap. The catalog side is mechanical: `cppl-recheck` gives the checker the summary of each key it parses from an asserted import whose identity starts with `cppl-model:`, only where the binding names the same configuration and the identity is exactly what the catalog writes, and the checker requires the import to equal it.

**[TCB-LIB-020]** Whether destroying a parameter of a standard library class runs code the program provides is read from the class Clang resolved (`library_destruction` in `clang/src/library_destruction.cpp`, `destroys_program_object` in `clang/src/types.cpp`), by what C++ states its destructor runs ([container.reqmts], [container.adaptors], [unique.ptr.single.dtor]): a container's that of its elements and of the function objects beside them, through `std::allocator`; an adaptor's that of its container; `std::unique_ptr`'s, with `std::default_delete`, that of the object it owns, unless that object's class has a virtual destructor a derived class may override or declares a deallocation function; and an exception class's, none. Each of those types is asked in turn. A class not listed, one the program or a third party's header specializes, a system header too (`implementation_entity`, `TCB-SOURCE-010`), and one given an allocator or a deleter of the program's count as running the program's code, so a parameter of it is refused. Trusted is that the library's destructors run what the C++ standard states and nothing else of the program's. Regressions: `parameter_destroyed_*` in `negative_struct_values`, `third_party_deleter` in `negative_third_party_headers`, `e2e_passed_objects`; mutation entries `library-destruction-*`, `third-party-destruction`.

TCB delta so far: kernel rules 0, axioms 0, term formers 0; trusted assumptions: the statement table and its summaries, bound to the configurations above, and the producer's key and pointer correspondence (TCB-LIB-019). No producer emits a summary yet and no verdict rests on one (`STATUS.md`, "Memory model status").

---

## 28.5 Smart pointers and library configuration

**[TCB-LIB-021]** For STDOBL-024 through STDOBL-026,
`clang/src/smart_pointers.cpp` trusts the normal continuation of
`make_unique` and `make_shared` to supply a fresh live scalar object with
the specified initial value. Empty construction supplies none. The model
assumes conforming allocation and deallocation, the default unique deleter,
and no observable program effects of those operations on tracked storage.
It preserves C++ allocation, destruction and exceptional exits. It makes
no claim of allocation success or leak freedom.

For a by-value scalar unique owner, the caller owes the storage and deletion
conditions in STDOBL-024. Unverified callers must meet them just as they must
meet a pointer precondition. The bridge checks for read-only use. The kernel
checks engagement separately at each dereference. The model retains the
same dependency on conforming default destruction.

For local handles, the bridge checks that the set is closed in one function body.
Each handle denotes an allocation or is empty. A shared copy adds a strong
owner. A move transfers ownership according to the selected overload. A
weak observer retains only an identity. Its count includes only the live
strong handles, and `lock()` obtains ownership exactly when that count is
positive. Reset, assignment and swap update the association. Discarding
`release()` removes access without claiming destruction. Ordinary storage
reads and writes follow the allocation's current version. Dereference
requires live ownership. A null comparison, including one through `get()`,
establishes no independent capability. Local handles cannot escape, and
aliasing constructors, raw adoption, user deleters, concurrency and
untracked observers are outside this model.

For a direct `static_cast` to a reference to the same handle type,
the bridge checks the written reference type and Clang's canonical types
before following the named source. This extends trusted correspondence
for MEM-004 and MEM-005. Binding a weak observer to an rvalue shared
handle leaves the source live, while a consuming assignment empties it
and drops the destination's previous ownership. The library assumption
remains visible. No new kernel rule or axiom is involved.

For CONSTRUCT-075 through CONSTRUCT-077, `scalar_lifetimes.cpp` uses the
same allocation assumptions. The trusted bridge checks straight-line
confinement, matches scalar deletion to a live declaration and maps a fresh
allocation to a distinct place. Placement requires the standard global
overload, a complete automatic scalar of the same type and an initializer
independent of the expired object. The replacement gets a new version.

For VERIFIED-037 and VERIFIED-038 the same confinement check also admits
direct local addresses and copies of them in straight-line scalar blocks.
The address must name a live initialized automatic integer or boolean of
the exact unqualified type. Qualification may add const. Each handle is
fixed at initialization. Its only uses are a direct dereference or the
initializer of another such handle. For scalars the scan excludes calls, volatile
accesses, pointer arithmetic, rebinding, escaping handles and lifetime
replacement. The bridge resolves each dereference to the original local
place before reading or writing its current version. These bindings
convey no allocation ownership or capability to another function.

For CONSTRUCT-012, CONSTRUCT-023 and DEFINEDBEHAVIOR-006 through
DEFINEDBEHAVIOR-008 the bridge also tracks a fixed pointer into a local
constant array of at most 256 const integers or booleans. It matches the
element type exactly and bounds each nonnegative literal offset before
addition. Formation permits the one-past position. Dereference requires
an initialized element strictly inside the same live array. The binding
retains the place of element zero and the declaration supplies the initial
offset. The scan excludes rebinding, escape and calls. Equality of direct
addresses of initialized automatic scalars and array elements uses Clang
declaration identity and the element index. Ordering and signed distance
require a common object. Distance counts elements.

For CONTRACTCOMP-012 and EDGECASE-005 an ordinary verified free function
may directly return its sole const lvalue reference parameter of integer
or boolean type. The bridge checks exact Clang type and declaration
identity. The postcondition describes the value in that place at exit.
Retaining the result as an alias in a verified caller additionally
requires the verified definition with internal linkage and an initialized
automatic scalar argument of the matching type. The binding points to
that local's place, so later writes change the value it reads. Evaluation
of the call still checks its preconditions. No exported value equation
establishes storage identity or extends a temporary's lifetime.

For CONSTRUCT-082 through CONSTRUCT-084, `coroutines.cpp` relies on Clang's
transformed body and on the standard semantics of `std::suspend_never`
and `std::coroutine_handle<>`. It checks trivial frame copies, stateless
protocol implementations, immediate resumption, no handle publication
and the source of the result. It charges the operand evaluations separately.
Frame allocation may throw. These checks extend trusted lowering. The
kernel still checks the resulting value and definedness obligations.

**[TCB-LIB-022]** The public operation summaries assume a conforming
implementation. For libc++, the driver binds that assumption to the
major release and stable ABI reported by the unit's own headers. It uses
the release limits and ABI decoder of TCB-LIB-017. This relies on the same
macro provenance and stable preprocessing inputs as that decoder. The
editor queries its copy of the active buffer. Ordinary verification
keeps the selected language mode in the interface configuration and
records the release beside each affected contract's model dependencies.
Imported dependencies retain their original release. An unsupported or
ambiguous libc++ configuration is refused. This binding does not certify
the library binary or establish a memory safety profile.

The TCB grows by the source correspondence, ownership analysis, release
binding and public operation assumptions above. The kernel calculus,
axioms, native ABI and erasure rules are unchanged. Verification semantics
`cppl-verification-19` invalidates the earlier interfaces and proof caches.
The `e2e_standard_library` and `negative_standard_library` regressions
exercise the public summaries, the ownership transitions and the
libc++ binding. The arithmetic tests check that substituting a known
floating payload preserves the distinction between its representation
and its C++ comparison result.

---

# 29. Erasure and lowering trust

Erasure/lowering connects verified C++L source to ordinary C++ runtime source. It is correctness-critical.

The governing semantic requirement is defined by `SPEC.md`:

```text
Sem_runtime(p) = Sem_runtime(erase(p))
```

for every accepted program within the supported semantics.

**[TCB-ERASE-001]** Proof-only constructs MUST erase without adding, removing or changing observable runtime behavior.

**[TCB-ERASE-002]** Runtime-bearing C++L constructs whose runtime representation is defined by `SPEC.md` MUST lower only to that representation.

**[TCB-ERASE-003]** Erasure MUST NOT remove explicit runtime validation, runtime branches, runtime side effects, required destruction, volatile/atomic operations, lifetime operations or other ordinary C++ behavior.

**[TCB-ERASE-004]** Erasure MUST NOT add hidden assertions, validators, proof interpreters, tags, fields, constructors, dispatch, branches, loops or changed calling conventions.

**[TCB-ERASE-005]** Ghost initialization/destruction may be erased only when the source semantics guarantee that no observable runtime behavior depends on them.

The erasure check precedes body lowering. `clang/src/ghost_types.cpp`
checks whether recording or destroying the object can execute user code.
It rejects owning containers, views and unsupported copies. The check in
`clang/src/ghost.cpp` includes default member initializers, implicit
construction and the destruction of temporaries. Expressions must be
observations with no runtime effect. A bare declaration gives a scalar
no fact until it has a value. A reference to a ghost outside a proof,
a clause or another ghost's initializer fails even on an unreachable
path. The erasure validator checks that the declaration disappears in
full. This extends the erasure TCB to the modeled object types
(`ghost_objects.cpp`, `negative_ghost_state`), with no new kernel rule,
axiom or assumption.

The bridge checks the tokens of the body against the markers and names
resolved by the ghost scan. A hidden marker, a declaration nested in an
expression, or an unresolved spelling of an in-scope ghost prevents
verification. This includes operands that libclang can omit after folding.
The recognizer also refuses ghost declarations in explicitly `constexpr`
or `consteval` verified functions. Removing an initializer there can
change whether a call participates in overload resolution.

**[TCB-ERASE-006]** A mismatch between the analyzed program and the runtime program MUST be an internal verification failure, never a successful weaker assurance result.

**[TCB-ERASE-010]** Erasing a claim that a path cannot occur (`SPEC.md` `ERASE-016`) MUST leave its `;` as an empty statement, so that a statement it was the body of keeps one and no control flow changes. Erasing the `;` with the claim's words would silently make the next statement that body.

**[TCB-ERASE-011]** A preprocessor directive inside a proof-only span or a runtime-bearing declaration MUST be kept in the runtime program byte for byte on its own line (`SPEC.md` `ERASE-017`), and the analysed program MUST be subject to it at the same point of ordinary C++. Erasing a `#pragma pack` with the Law around it changes the layout of every record after it; erasing a line marker moves every line after it, which `__builtin_LINE()` and `std::source_location` observe.

In this implementation the lexer records each directive line it passes over (`compiler/frontend/src/lexer.cpp`), blanking skips them (`compiler/frontend/src/projector.hpp`, `blank`), and a lowering states each on its own line (`in_place_of`). The analysis text keeps one where it stands where its span is kept in place, and states each other than a line marker after the C++ it generates for a Law, a proof, a refinement, a claim or a split, in the scope the declaration stood in (`directives_within`). One inside an expression or a statement C++L states is refused by name (`refuse_misplaced_directives`), since the analysis text copies that expression into generated C++.

**[TCB-ERASE-012]** Erasure and lowering MUST keep every byte of ordinary C++ at its line and column (`SPEC.md` `ERASE-018`), and the analysed program MUST give ordinary C++ after a C++L construct the line and column the runtime program gives it. A position is a value C++ can observe and pass as a template argument, so a column the two programs disagree on is a specialization verified that the program never instantiates.

The projector checks preprocessed tokens before folding can hide a query in a type or template argument. It refuses direct function-name and position builtins in text it replaces, in ghost declarations and in bodies whose signature uses a rewritten carrier. A qualified `current` there is conservatively refused because a type alias can name `std::source_location`. This check covers direct spellings. Agreement for implicit queries in callees and default arguments still depends on the bridge's call and constant-expression checks.

In this implementation a lowering is padded with spaces to the length of its declaration's last line (`compiler/frontend/src/projection.cpp`, `in_place_of`), and a validation's callee lowers to a name one character shorter than `validate<R>` and a space; a refinement whose alias and validator are longer than a declaration written on one line, with code after it there, is refused (`lowering_moves_columns`). The validator checks that what follows each lowering on its line keeps its column, and refuses the program otherwise (`compiler/erasure/src/erase.cpp`, `columns_preserved`). In the analysis text, everything after generated C++ resumes on a line of its own, under a line directive and indentation that put it at the line and column the scanned text has it at (`resume_at`). The column is the byte's column in the preprocessed text, which is the text both programs are compiled from, and not the column its author wrote it at: the preprocessor writes a run of whitespace between two tokens as one (`COMPATIBILITY.md` 13).

**[TCB-ERASE-013]** An erased shared header (`SPEC.md` TU-006, TU-007) MUST differ from the header only by the deletion of C++L constructs, and MUST NOT be read by any C++L consumer as evidence: a contract reaches a C++L caller only through the header that states it and the defining unit's verification interface (`TCB-XTU-001`). Native code compiled against an erased header is unchecked code, and no claim C++L reports rests on it.

In this implementation the erased header is checked before it is written (`compiler/erasure/src/header.cpp`, `compiler/driver/src/header_erasure.cpp`): every byte that differs must be a space in place of a byte of a non-directive line other than a newline; each language mode that read the header must preprocess the erased header, under the header's own name, to the header's tokens and directives on the same lines with its recognized proof-only spans removed, and no C++L construct or domain may be left; and Clang must accept it in each such mode. Each reading uses the unit validator's boundary checks (29.2). The mapping to written tokens checks inner construct words and domain markers as well as both ends. The recognizer, lexer, mapping and Clang's preprocessor remain part of the correspondence TCB. Native acceptance can detect leftover syntax but cannot establish that the right declaration was erased. The binding test compiles a consumer from declarations extracted by Clang (`tests/e2e/erased_headers.sh`).

## 29.1 Refinement lowering

**[TCB-ERASE-007]** A non-indexed refinement lowers to an ordinary representation equivalent to its base type as required by `SPEC.md`.

**[TCB-ERASE-008]** An indexed refinement lowers without runtime index metadata; proof-only indices MUST NOT become hidden runtime state.

For REFINE-066 and REFINE-067, the projector retains the original default on the
runtime alias and leaves it off the predicate probe. The bridge checks
the physical identity of the resolved family and the structure of its
defaults before accepting their use in proof-only text. It reads a
default from its declaration in the context of earlier indices, then
checks representability exactly as for written indices. The family
identity and the completed vector determine membership. The Rocq
completion theorem is conditional on this translation and does not
establish C++ lookup or instantiation neutrality.

**[TCB-ERASE-009]** Lowering MUST diagnose erased-signature collisions rather than relying on refinement identity at native ABI level.

## 29.2 Independent erasure validation

An implementation SHOULD independently validate erasure/lowering where practical.

Such validation can reduce the trusted erasure implementation only to the extent that the validator checks the complete semantic property needed for runtime preservation.

This implementation's validator (`compiler/erasure/`) checks the runtime text against the analysed text byte by byte. Outside the recognized proof-only spans and runtime-bearing declarations nothing may differ; inside a proof-only span every byte must be blank except a newline and the bytes of a preprocessor directive line, which must be exactly as written (`TCB-ERASE-011`), so no proof-only text is left behind and no directive is lost; each refinement must be exactly the canonical alias recomputed from its declaration, directives included, and what follows it on its line must keep its column (`TCB-ERASE-012`); and the line count must be unchanged. The driver writes the program Clang compiles only after this check passes, and from the text it checked. A failed check is an internal error (`TCB-ERASE-006`).

The unit validator checks lexical boundaries against the original token stream
before it accepts deletion. Each `verified`, `pure` and `unsafe` marker must be
exactly its token. Law and proof headers must account for their parameters and
clauses. The first matching delimiter ends each clause and proof body. The last
clause of a contract or loop must stop before the next token, and the first
outer semicolon ends a ghost declaration or a standalone path claim. These
checks catch a span widened over `static` even when the projector and the
recognizer agree on the wrong bytes (`unit_projection_test`).

The lexer and the recognizer remain in the correspondence TCB (`TCB-SOURCE-002`).
The check assumes the lexer identified the tokens correctly and the recognizer
identified all constructs and assigned the right role to each. Tests also compare
the output with hand erasures, including assembly in each supported standard
and a client compiled by Clang linked against a library with dependent signatures
(`e2e_erasure_equivalence`, `e2e_abi_equivalence`). The check adds no kernel
rule, axiom or trusted premise.

---

# 30. Native compiler, linker, ABI and execution trust

The final executable depends on ordinary compiler/toolchain correctness.

**[TCB-RUNTIME-001]** Claims about the native executable depend on the selected C++ compiler correctly implementing the supported C++ semantics used by the verified program.

**[TCB-RUNTIME-002]** Linker symbol resolution, LTO, ABI lowering, calling conventions, object layout and runtime-library selection are part of the runtime trust chain when they can affect the verified behavior.

**[TCB-RUNTIME-003]** Compiler optimization is outside the logical TCB but inside the runtime trust chain for executable-level guarantees.

**[TCB-RUNTIME-004]** Miscompilation must not be described as a failure of the proof kernel; trust reports SHOULD distinguish proof validity from compiler/runtime preservation.

**[TCB-RUNTIME-005]** Hardware and execution-environment behavior required by the theorem is part of the runtime/environment trust chain unless independently verified or constrained by the theorem's scope.

## 30.1 ABI promises

**[TCB-ABI-001]** Where `SPEC.md` promises that verification metadata does not alter native ABI, the lowering and native interface emitted by C++L are runtime-TCB responsibilities.

The snapshot follows a direct parameter or result pointer or reference
to a complete record or enumeration. It compares field order and widths,
inline subobjects, direct bases, enumerators and virtual declarations even
when the symbol, size and alignment agree. It stops following object
pointers inside the layout. An incomplete handle stays opaque. No layout
observation supplies a lifetime or access capability. The comparison uses
the existing libclang trust boundary (TCB-ABI-001, ABI-001).

**[TCB-ABI-002]** Cross-language/foreign ABI assumptions MUST be explicit in compatibility/trust metadata where they affect verified behavior.

For each verified function of external linkage this implementation also compares two observations of the ABI. The erased bytes are parsed once more by Clang without any C++L, for the same target, and the observed symbol, calling convention, parameter and result types, sizes, alignments, field and base offsets, virtual overrides and enumeration types (`clang/src/abi_snapshot.hpp`) must equal those of the analysed declaration. The exception specification of a member that its class defaults without writing one is left out of both: Clang works it out only once something asks for it, and it follows from the members and bases, which are compared. A difference or an unresolved layout refuses the compile. This detects a lowering that changed a declaration. Both observations come from the same Clang, so it is no proof that the native backend implements the ABI (TCB-ABI-001).

---

# 31. Translation units, modules and verification metadata

Native ABI does not carry all proof metadata. Sound modular verification therefore depends on trustworthy verification interfaces.

**[TCB-XTU-001]** Imported metadata MUST be bound to the exact semantic declaration/entity it describes.

**[TCB-XTU-002]** Imported contracts, refinements, effect summaries, proof evidence, purity/termination guarantees and trust closures MUST preserve semantic identity across translation units/modules.

**[TCB-XTU-003]** Missing metadata MUST cause the dependent verification step to fail closed; it MUST NOT be reconstructed by guessing from native signatures.

For MODULE-002 the bridge relies on Clang's physical source locations
to distinguish the local projected definition from a body visible through
a compiled module. The build supplies consistent Clang module files,
sources and objects. An imported declaration still requires the ordinary
verification record, including the native linkage check and the assumption
closure. The module file provides no verification evidence.

Clang's cursor walk can omit the declarations inside an `export` block.
The bridge uses the indexer to include local exports in declaration scans
(`clang/src/collect.cpp`). It does not import proof evidence from that index.
The indexer does not enumerate the exports of an imported module. In a unit
with imports, a scan alone therefore cannot rule out a competing overload,
tuple specialization, allocation function or override of a non-final method
in a non-final class. Checks requiring that exclusion conservatively refuse
the operation (CLASS-016, MODULE-002).

**[TCB-XTU-004]** Stale metadata MUST NOT remain valid after a semantically relevant declaration, definition, compiler semantic mode, trust assumption or model changes.

**[TCB-XTU-005]** A metadata transport format MAY be implementation-specific, but its correctness is part of the artifact/correspondence TCB unless every imported claim is independently reconstructed and rechecked.

**[TCB-XTU-006]** Interface identity MUST resist accidental collision across overloads, templates, namespaces, modules, generated names and source remapping.

## 31.1 Verification interfaces as implemented

Verification interfaces carry contracts and can also carry Law evidence
across translation units (`--cppl-emit-interface`, `--cppl-import-interface`,
TUBOUND-002 to TUBOUND-014, RFC 0017). For a function contract the importer
relies on the producer's verification record and the implementation binding
described below.

For TUBOUND-004 the bridge and elaborator carry an additional
correspondence obligation. Each side binds the Clang-resolved native
prototype to the crossing statement. A shared formal integer domain and
symbol can conceal different result types or C-linkage parameters.
This check trusts libclang's canonical types, adjusted arguments, exception
specification, calling convention and the bounded layout observations of
`AbiSnapshot`, including the receiver and complete direct referents.
An internal default constructor of a sequence in a system header can
have a dependent `noexcept` that Clang instantiates in only one unit.
The interface binds that nullary constructor to the identity and declared
type of its template pattern, including the condition. This relies on
consistent library definitions across units and Clang's identification
of the pattern. It leaves the boundary function's resolved exception
specification, object layout and erasure checks intact. Verification
semantics `cppl-verification-18` invalidates earlier interfaces and caches.
An incomplete referent supplies only its opaque identity. The interface
relies on collision resistance of the framed digest. The separate erasure
check compares the full observations directly. Neither check authenticates
an interface or proves whole-program agreement of C++ definitions.
The kernel and its rules are unchanged.

For an ordinary Law the importer supplies its own goal. The reader matches
definitions by name and content and requires a canonical encoding. Each
premise must match the proposition of a trusted Law in the receiving
unit. The importer adjusts hypothesis indices to the local declaration
order, closes the proof over those premises and calls `kernel::check`.
The claim and its users retain that local trust closure. A name, a digest
or a local Law still awaiting proof cannot establish a premise. The
producer and proof search gain no authority over the receiving kernel
(`e2e_law_exchange`, `e2e_named_laws`, `negative_named_laws`).

Every kind of thing a claim across units can rest on is its own category, and none is recorded, carried or reported as another (`SPEC.md` TUBOUND-002):

```text
interface bytes             untrusted parser input: refused unless well-formed,
                            intact, compatible and current (TUBOUND-005)
interface provenance        trusted build and reuse input: this TCB, since no
                            interface is authenticated (TCB-XTU-010)
imported verified contract  an external verified dependency: proven by another
                            unit, believed here on the interface's provenance
trusted law                 a logical trusted assumption (§25)
library model               a trusted semantic model of a library (§28)
unsafe boundary             an unsafe runtime dependency (§26)
runtime validation site     a validation expression a proof took a fact from
                            (§26.3); runtime behavior, not an assumption
```

A claim proven through an imported contract inherits that contract's recorded closure, each category apart, and rests on the record itself as well. It is therefore never listed under `Assumption-free claims`, however little the record rests on: the record is believed on the provenance of the interface, which nothing authenticates, and a deliberately edited interface whose checksum is recomputed could otherwise make a claim resting on an unproven contract appear free of assumptions (`SPEC.md` TUBOUND-014). It is listed under `Interface-dependent claims` with every record it rests on, the interface each came from and what each record's proof rested on, and the report states that interface provenance is unauthenticated whenever an interface was imported.

What the consuming unit does not have to believe, because it checks it itself:

```text
what the contract means     rebuilt from the consumer's own declaration and
                            compared, by a canonical statement identity, with
                            the one recorded (TUBOUND-004); nothing recorded is
                            read as a proposition
which function it is        the name this unit gives the consumer's own
                            declaration, with external linkage: Clang's USR,
                            and with it the symbol the declaration is linked
                            as where the unit declares another under that USR
                            first; compared with the one recorded, and the
                            symbol with the one the record is bound to
                            (BIND-003)
what callers must prove     the consumer's own preconditions, discharged by the
                            kernel at every call like any other obligation
what follows the call       every condition supposing the recorded
                            postcondition is checked by the kernel
which models it names       every library model a record names is one this
                            compiler has, under the name it gives it; a record
                            naming any other is refused whole (TUBOUND-005)
```

What it does believe, and so what joins the artifact and reuse TCB:

```text
the producing compile       that the unit which wrote the interface really
                            proved each recorded contract; the consumer never
                            re-checks it (Composition::established)
the emitter                 that an entry is written only for a contract every
                            obligation of which the kernel accepted, with the
                            closure close_trust computed for it
the reader and validator    that a refused interface is refused: format,
                            version, checksum, configuration, staleness, models,
                            conflicts, dependency closure and cross-unit cycles
                            (compiler/artifact, compiler/driver/src/interface_io,
                            generate_contracts in obligations/src/contracts.cpp)
the semantics identity      that two compilers of one release with one declared
                            semantics version and one verifier semantics digest
                            give a recorded result one meaning; the version is
                            kept by hand, the digest and the classification of
                            sources it covers by the build (TCB-XTU-008)
the result identity         that two records with one verification-result
                            identity let a caller conclude the same thing
                            (artifact::identify, TCB-XTU-009)
the statement identity      that two statements with one identity are one
                            contract (obligations/src/interface.cpp); this is
                            correspondence TCB as well, since it decides which
                            proposition the kernel is asked to suppose
the interface's provenance  that the interface imported is the one the
                            producing compile wrote: nothing authenticates it,
                            and its integrity digest detects only a change
                            after which the digest was not recomputed
the object's correspondence that the object linked is the one compiled with
                            the unit that wrote the interface: established by
                            a link cppl drives, which checks it (31.2); a
                            compile reports it as conditional until then
```

**[TCB-XTU-007]** A claim proven through an imported contract MUST be reported with that contract, the interface that recorded it and the verification-result identity of the record, and, each in its own category, with every trusted law, library model, unsafe dependency and runtime validation site the producing unit's proof rested on and every further imported contract it was proven through, transitively across units. An imported contract MUST NOT be reported as a trusted law or as a library model. The claim MUST NOT be reported as assumption-free, and the imported contract MUST NOT be counted as proven by the consuming unit. The report states that interface provenance is unauthenticated whenever an interface was imported, so `Assumption-free` cannot be read as saying that any artifact was authenticated.

**[TCB-XTU-008]** An interface MUST be bound to the configuration that gives its records meaning, compared exactly: the compiler version; the verification semantics the producing compiler implements, identified twice, by the version `obligations::kVerificationSemanticsVersion` declares and by the verifier semantics digest computed at build time from every source of the components that implement verification (`cmake/VerifierSemanticsSources.cmake`); the kernel and formal-core versions; the Clang that resolved C++ semantics; the language mode and the target. It MUST also be bound to the content of every file its unit was preprocessed from, so an edit after it was written makes it stale. This implementation takes those files from the preprocessor's line markers and from the dependency rule Clang writes for the unit (`-M`), which alone names a resource `#embed` reads; a rule it cannot read whole is refused, and no interface is written. Content is compared, never a timestamp or a path of the interface. The digest of the compiler's executable is recorded for audit (TCB-VERSION-004) and not compared, so two builds of one compiler version from the same semantic sources use each other's interfaces. Keeping the declared version honest is an obligation of the reuse TCB: it MUST change with any change that could make a recorded result mean something else (TCB-VERSION-003). The digest is the mechanical guard on that obligation, not a replacement for it: a change to a byte of a semantic source, or a file added to a semantic component, changes it whether or not the version was bumped, and every source under the code roots is classified as semantic or, with a stated reason, not (`tests/architecture/verifier_semantics.sh`). What the digest does not cover is a semantic change made outside those sources, such as in the toolchain that compiles them; the compiler, kernel, core and Clang versions and the target stand for that. A compiler of these semantics gives every library model one identity and one name, so a record naming a model this compiler does not have, or a model under another name, was not written by one, and the interface is refused whole (`known_library_model`).

The target comparison includes the effective ABI. The first semantic flag records `cc1-abi` and the length-delimited options selected by Clang for the target CPU, features, calling convention and layout (`job_abi` in `compiler/driver/src/target.cpp`). The remaining flags retain the original driver arguments. A source import compares the ABI with its own compile job. A validated link also compares the targets and ABIs of the interfaces it binds. Missing ABI information prevents reuse. Different CPU or feature selections can therefore cause a conservative refusal. With embedded bitcode the final IR job can repeat just the machine ABI options of the source job. This relies on Clang preserving the other ABI decisions in IR. Agreement on options does not establish agreement on layouts selected by source directives or the ABI of an unrecorded object.

**[TCB-XTU-009]** A record MUST be usable only while every record it rests on is imported with the identity it had when the dependent proof was made, and two records of one function that differ MUST make both unusable, as an error naming both interfaces. Staleness therefore propagates along the dependency chain rather than stopping at the unit that changed. The identity is by meaning (`artifact::identify`): the callable, the semantic statement identity, the totality, and by identity each trusted law, model, unsafe block, runtime validation site and further record the result rests on. A record's name, its contract's description, the names and locations its assumptions are reported with and the predicate a runtime check established are provenance, excluded, so rewording them changes no dependent's standing and cannot be used to make two different results look alike either.

**[TCB-XTU-010]** A hand-edited interface whose checksum is recomputed is not detected: the checksum establishes integrity, not authenticity (TCB-ARTIFACT-003). Interfaces are therefore trusted build inputs of the reuse TCB: whoever can write one the build imports can make a caller assume a contract that was never proven. Such an edit can never make one kernel-checked, and every claim resting on it is reported as resting on that record, with the interface it came from, and never as assumption-free (TCB-XTU-007); the report states that the provenance of every imported interface is unauthenticated. What such a record says of itself cannot rewrite that report either: every text read from an interface, a law's or a model's name, a file, a symbol, a contract's description, a runtime check's refinement, the unit it names and a function's name, is shown in the trust report and in diagnostics with each byte outside printable ASCII escaped (`artifact::displayed`), so a name holding a newline cannot add a line of its own. That holds for the reasons an interface or a record is refused as much as for what an accepted one reports. Authenticating interfaces, or transporting evidence to re-check, is left to a later design (RFC 0017).

**[TCB-XTU-011]** The closure a record carries MUST be complete. Every category of trust-reportable dependency a claim of the producing unit rests on, its trusted laws, library models, unsafe blocks and runtime validation sites and the further records it was proven through, with everything those records carry, is written into its record (`exported_contracts` in `compiler/obligations/src/interface.cpp`), read back into the consuming unit's closure (`import_contract` and `close_trust`) and written again into that unit's own records. What a report says a claim through an imported contract rests on is only as complete as this, which is part of the reporting TCB: a category dropped anywhere on that path would make a claim resting on an assumption look free of it. Each category is checked on its own, withheld from the export, from what is carried on and from the import, by the mutation tests `xtu-laws-exported`, `xtu-unsafe-exported`, `xtu-models-exported`, `xtu-dependency-exported`, `xtu-laws-carried`, `xtu-unsafe-carried`, `xtu-models-carried`, `xtu-dependencies-carried`, `xtu-laws-imported`, `xtu-unsafe-imported`, `xtu-models-imported`, `runtime-check-exported`, `runtime-check-carried-on` and `runtime-check-imported-closure`, against callees alike but for a trusted law, a library model, an unsafe block or a runtime check, each used directly and through a third unit (`tests/fixtures/cross_tu/closure*.cpp`, `tests/fixtures/runtime_validation_cross_tu/`, `tests/e2e/cross_tu.sh`, `tests/e2e/runtime_validation.sh`), and a record resting on one of each (`tests/unit/cross_unit_contracts_test.cpp`). Trusted memory requests travel as named premises with application identities (TRUSTED-010). A call lacking a contract is refused. Totality crosses as recorded (TUBOUND-007).

TCB delta of this feature: no kernel rule, no axiom, no term or proposition former, no change to what the kernel accepts. The artifact and reuse TCB grows by the components listed above; the reporting TCB grows by the imported-closure propagation in `close_trust` and its report, whose completeness decides what a claim through an imported contract is reported as resting on (TCB-XTU-011).

Format version 3 adds the `runtime` category (`SPEC.md` RUNTIMECHECK-015): each runtime validation site a recorded contract rests on, with its location, the refinement it tests and, shown only, its predicate. Its location and refinement are part of the verification-result identity, so a record from which a site was edited away is not the record a dependent was proven through (TCB-XTU-009). An interface of version 2 is refused, since it could not say whether a contract rested on a site.

Format version 4 binds each record to its implementation (31.2): the interface names the object its compile wrote, by SHA-256, each entry names that object and the native symbol defining its function, and the unit names the records its claims rest on. The native symbol is part of the verification-result identity; the object is not. An interface of version 3 is refused, since it could not say which code was proven.

Format version 5 records the owning function's Clang USR and the probe's
physical byte offset in the analysis buffer for each validation. Both enter
the result identity (RUNTIMECHECK-015). A repeated path to one expression
contributes one site. Two expressions with equal presumed coordinates under
`#line` contribute two. A caller carries each origin unchanged across
unit boundaries. The predicate text remains for display.

Format version 6 records external definitions by native symbol for comparison
at a link (31.2). Versions 1 to 5 lack those records and are refused.

## 31.2 Binding evidence to the implementation

A record says what was proven of the code one compile produced. Before format version 4, nothing tied the object a program linked to the interface a caller imported, so a caller's claim held of whatever the build happened to link (31.1). This implementation binds them as `SPEC.md` Annex L.2.2 (BIND-001 to BIND-008) and RFC 0032 CLI-030 define, without changing the object: C++L objects stay ordinary native objects, linked by the native toolchain, and binding adds no packaging and no runtime.

```text
compile with an interface   writes the object, then reads it: its SHA-256 and
                            the symbols it defines; every record names the
                            object and its function's symbol, which the object
                            defines once, as code (BIND-001)
compile relying on records  reports the reliance as conditional, pending link
                            validation, in text and JSON (BIND-005)
link cppl drives            before the native link runs: each imported
                            interface is bound by digest to an input it names;
                            each record is defined by that input, as code, and
                            by no other input, in an archive by the member it
                            is bound to and no other member; every record a
                            linked unit's claims rest on is held (BIND-004 to
                            BIND-006)
library build cppl drives   validated as any link; the native toolchain builds
                            the library; its interface names the library and
                            every object it was built from, an archive read
                            back member by member, a shared library's records
                            of functions it does not export marked so (BIND-002)
```

What the binding check does not have to believe, because it reads it itself: the bytes of every input the link names, by digest; which symbols each defines, and how; which records each linked unit's claims rest on, as its interface names them; and which interface each record comes from.

What it does believe, and so what joins the artifact and reuse TCB:

**[TCB-BIND-001]** That the compile which wrote an interface bound it to the object that compile produced, and that the object's symbol for each recorded function is the one Clang gives it (`clang_Cursor_getMangling`). The interface is written after the native compile, from the file it wrote (`bind_to_object` in `compiler/driver/src/link_binding.cpp`); a record bound to another symbol than the one a consumer's calls link to is refused where it would be used (`SPEC.md` BIND-003). An interface edited with its checksum recomputed can name another object or symbol, as it can name another contract (TCB-XTU-010): binding establishes which implementation the build links, not who wrote the interface.

**[TCB-BIND-002]** That the llvm-nm of the LLVM installation this compiler was built with (`CPPL_DEFAULT_LLVM_NM`, never one found on the path) lists the symbols a file defines or imports as the native linker sees them: an object's, each archive member's, and a shared library's dynamic symbols. Its listing is read strictly, and a line it cannot read refuses the file (`compiler/driver/src/native_files.cpp`). A function's code is bound only where llvm-nm lists it as `T`, defined in a text section, and does not list it as weak: definitions are listed twice, the second time with `--no-weak`, since llvm-nm writes a Mach-O weak definition as `T` and leaves it out of that listing as it does a weak symbol of any format. An additional `--undefined-only` listing checks for references to the allocation handler setter (TCB-LIB-006). Imports never count as definitions. A weak, indirect or other definition is not bound. A COFF object keeps an inline function or a template instantiation in a COMDAT section, which no listing tells from other code, so the producing compile also leaves out the record of every function Clang gives vague linkage: one Clang reads as inline (`clang_Cursor_isFunctionInlined`), and an instantiation of a template, implicit or explicit, which `clang_getSpecializedCursorTemplate` relates to a template and which reports itself declared where the template is, while an explicit specialization is a verified declaration of its own, written elsewhere, and is bound as any function is (`clang/src/bridge.cpp`). Such a function, which each unit using it defines and verifies itself, is relied on through no record. Clang's C API has no predicate for the kind of a specialization, so that an instantiation reports the template's own location is trusted, as the keying of its contract to the primary's already trusts it (SPEC.md TEMPLATE-001); an explicit specialization misread as an instantiation loses its record rather than gaining one. A file whose kind is not recognized, a thin archive and a universal binary are refused; an archive's members are read by the implementation itself (`compiler/driver/src/archive.cpp`), each digested and listed on its own.

**[TCB-BIND-003]** That the inputs a link names do not change between validation and the native link, which reads them after it. Validation and the link run as one command, and the files are the build's own; a party able to replace a build input while the build runs is outside what this check detects, as for a source file between preprocessing and compilation.

**[TCB-BIND-004]** That nothing the link takes from outside the files its command names defines a bound symbol: libraries found by search (`-l`), the toolchain's own libraries and runtime, and files passed through to the linker (`-Wl,`, `-Xlinker`). Validation does not read them, and the link report states this assumption. Arguments read from a response file are not seen, so a link reading one is refused (`SPEC.md` BIND-008). That the shared library a program loads at run time is the one a link bound is likewise an assumption, stated in the report whenever a record relied on is bound to a shared library (`SPEC.md` BIND-007, Annex L.5).

**[TCB-BIND-005]** That the archiver or linker a library build runs built the library from the inputs validation read. A static library is read back member by member after it is written, and each member must be one of those inputs, so an archive is checked against them; a shared library is not, since what it was linked from is not kept in it, and its digest binds what the linker wrote. Which functions a shared library exports is read from its dynamic symbols; the record of one it does not export is kept, marked so, and its binding rests on the library's own link (`SPEC.md` BIND-002), as the library's internal calls to it do.

Before reporting implementation binding, the driver checks the arguments
forwarded through `-Wl,`, `-Xlinker` and `--for-linker` against the supported
linker options in `compiler/driver/src/link_binding.cpp`. These include
runtime search paths, library names and export visibility controls.
Unrecognized forwarded arguments, symbol aliases, wrappers, definition
assignments and `-T` linker scripts prevent validation. Such options can
redirect calls even when the input symbol tables agree.

For Mach-O files named on the command line, including objects inside
archives, validation inspects the load commands and refuses interposition
sections identified by name or section type. It refuses malformed section
bounds and load command tables larger than 64 MiB. The link report states
the remaining assumption that the loader and unchecked libraries do not
redirect bound calls at run time.

A function can be proved using a weak or inline definition for which
the object carries no separate verification record. For each input
compiled by the validated link or described by a bound interface, the
driver checks its replaceable symbols against strong code definitions
in the other named inputs. A match prevents validation even if the
replacement would behave identically. This check depends on the native
symbol distinction in TCB-BIND-002. It cannot distinguish two weak
implementations or recover an inlined definition absent from the object.

When a C++L build compiles multiple source units and links them together,
the driver also compares their external definitions before issuing the
link report. This uses the same Clang IR comparison and limits as the
profile check in section 37.1 (`shared_definitions.cpp`). It can compare
copies in those sources even if a later optimization removes them.
The interface of each separately compiled unit records the digest of
each such definition, including the sets of callees and handler digests
for unwinding. A definition the reader cannot compare is recorded with
`-`. A second definition of that symbol prevents validation. A library
carries the union of its checked units' definitions. The driver checks
agreement among the imported interfaces and the units it compiles
together before reporting validation. This depends on the producer
recording every relevant definition. If a named native input defines
a recorded symbol but supplies no definition record of its own, the
driver refuses validation. A body absent from every unit's IR and
symbols supplied only by the loader remain outside this comparison.

The same source and native input checks reject definitions of global
allocation, deallocation and termination functions recognized by
`library_symbols.cpp` (DECLCOVER-031). A library operation can call
them implicitly and their effects would be missing from the summary.
This also applies to an explicitly named library exporting those symbols.
Search libraries and replacements introduced at load time remain
assumptions of the build.

A command with imported interfaces that compiles and links in one step
runs the same validation on its compiled objects, in the original input
order. It must link the files it validated. Response files, colliding
saved objects and unsupported side-file options are refused before linking.
The driver and its mapping of source inputs to link inputs are part of
the existing implementation-binding boundary (`e2e_one_step_link`,
`negative_one_step_link`). Frameworks, XCFrameworks and DLL import
libraries remain outside the supported link formats.

TCB delta of this feature: no kernel rule, no axiom, no change to what the kernel accepts, and no claim newly established. The artifact and reuse TCB gains the binding check and the assumptions TCB-BIND-001 to TCB-BIND-005, and loses the unchecked correspondence between the object linked and the interface imported, for every link cppl drives.

---

# 32. Proof artifacts, caches and incremental verification

Caching is a performance feature, never an additional proof principle.

## 32.1 Preferred zero-trust reuse

The preferred design stores proof evidence plus complete semantic dependency identity and rechecks that evidence before use.

**[TCB-CACHE-001]** A cache that stores only a prior Boolean verdict and reuses it without independent validation is part of the artifact/reuse TCB.

**[TCB-CACHE-002]** A cache MAY be outside the proof TCB only when corruption/staleness can at worst cause a cache miss or invalid evidence that a trusted checker rejects.

**[TCB-CACHE-003]** Cache keys/dependency manifests MUST include every semantically relevant input needed to distinguish proof validity.

At minimum where relevant:

```text
formal proposition / obligation identity
resolved C++ entity identity
source/preprocessed semantic hash
formal type and refinement definitions
called contracts/effect summaries
imported Laws and proof artifacts
trusted-assumption identities and contents
core calculus version
checker/kernel version
semantic-model version
selected C++ language mode
target/ABI properties used by the proof
library models and versions
solver/certificate format versions
verification configuration affecting meaning
```

**[TCB-CACHE-004]** A missing dependency MUST invalidate reuse rather than default to compatibility.

**[TCB-CACHE-005]** Incremental invalidation MUST be monotone with respect to uncertainty: uncertainty causes recomputation/refusal, not reuse.

## 32.2 Artifact authenticity

**[TCB-ARTIFACT-001]** Imported proof artifacts MUST be syntactically and semantically validated before use.

**[TCB-ARTIFACT-002]** If artifact authenticity or provenance affects whether evidence is accepted, the authenticity mechanism is part of the artifact TCB.

**[TCB-ARTIFACT-003]** Cryptographic integrity can establish artifact identity/integrity but does not establish theorem validity; proof evidence still requires semantic checking.

## 32.3 Independent rechecking

A compile that verifies can write the evidence its kernel accepted (`--cppl-emit-evidence=<file>`; the format is `compiler/artifact/include/cppl/artifact/evidence.hpp`): the definitions the kernel admitted and, for every obligation and every proof of a law instance, its proposition, the trusted premises it was proven relative to and the proof term the kernel accepted, arithmetic certificates included. The document names the kernel and formal-core versions, and, for diagnostics only, each entry's identity, origin, subject, source location and strategy. `cppl-recheck <file>` (`tools/cppl-recheck`) reads it in another process and puts every proof to the kernel again. With `--resource <certificate>` it then puts a resource certificate bound to that evidence to the independent resource checker against the evidence as the kernel found it (15.1, TCB-RES-006), reports its verdict and every assumption it rests on, and exits nonzero when it is rejected.

**[TCB-RECHECK-001]** The rechecker's TCB is the kernel (`Context::define`, `kernel::check`) and the little it does around it: it builds each entry's proposition from the goal and the premises the entry lists, folded as `obligations::relative_to` folds them (`artifact::checked_proposition`), requires the proposition the kernel accepted to be that one, and reports the status. It links no front end, Clang bridge, elaboration, obligation generation or automation: beside the kernel, only the evidence and certificate formats, the resource checker (15.1) and the digest that binds a certificate to evidence, and `tests/architecture/recheck_boundary.sh` checks both what its sources include and what its binary defines. A PROVEN it reports rests on none of the components that produced the evidence, and none of the compile's path from the kernel's acceptance to a reported status (36.3).

**[TCB-RECHECK-002]** The reader is trusted only to reject, never to accept. The file is untrusted input: at most `kMaxEvidenceBytes` of it is read, and every count, string and nesting depth is bounded. A document that is malformed, of another format version, or written for another kernel or formal-core version is refused whole, and the tool exits nonzero. What the reader accepts is a document whose canonical writing (`write_evidence`) is the file, byte for byte, so the document the kernel checks is the one the file's text denotes, whatever the reader does: a fault in the reader can only make it refuse. What is trusted in its place is that the writing is injective, so that one text denotes one document: every form opens with a tag naming its former, its fields come in a fixed order, a string carries its length and an integer has one spelling. The writer and the reader each handle every former of the kernel's types exhaustively, and a former added to the kernel fails to compile until it is written, read and seeded in the fuzz corpus (`compiler/artifact/src/evidence_names.hpp`), so an unknown former is never skipped. Versions are bound by name (TCB-VERSION-001): a kernel that changes what it accepts changes its version (TCB-VERSION-002), and a document for another refuses to be checked.

**[TCB-RECHECK-003]** No premise is hidden. The proposition put to the kernel is the rechecker's own, built from the goal and the premises the entry lists, and the verdict names every premise. An entry proven relative to premises is reported RELATIVE, never PROVEN, and counted apart from the entries proven assumption-free, as the trust report counts claims relative to trusted laws: the file may list any premise, even the entry's own goal, so a proof resting on one establishes the goal only where the premises hold. A premise with no name could not be named, and the document is refused. An explicit assumption has a name, no proof and no premises. Its proposition must be closed and well typed (TRUSTED-005). The rechecker puts the identity implication `P -> P` to the kernel under an empty context of hypotheses. That acceptance is discarded. The entry for `P` stays TRUSTED. An entry with no proof that lists premises is rejected. A definition the kernel refuses refuses the whole document.

The reader charges each premise for its position in that implication chain
and the goal for the whole chain. This bounds nesting even when the file
writes all premises as siblings. In-memory replay bounds the count before
constructing the chain. These are additional rejection checks. Neither the
evidence syntax nor the kernel's proof rules change.

**[TCB-RECHECK-004]** A recheck establishes that every claim the file lists is proven, by this kernel, from the definitions the file lists. It does not establish that those are the claims and the definitions of a given program. That the obligations are complete for the source, and that the definitions mean what the source means, remain the correspondence TCB of the compile that wrote the file (7 to 17, 29), and that the file was written by that compile is unauthenticated (TCB-ARTIFACT-003). A claim removed from the file therefore goes unnoticed, while one added to it must be proven like any other. A claim's evidence is rechecked in full, whatever it uses: the kernel's proof terms have no reference to another proof, so a written proof another one uses is part of that proof's term.

**[TCB-RECHECK-005]** Evidence is written only for what the kernel accepted. The compile records the evidence only after every obligation of the unit was proven or is an explicit assumption, and refuses to record an entry the kernel did not accept (`record_evidence`). A compile that fails for any reason removes any file at that path before it exits, as it does the interface and the trust report (`withdraw_artifacts`), so a stale file is never left beside a failed compile.

**[TCB-RECHECK-006]** A compile that verifies also rechecks its own evidence before it erases anything, whether or not the evidence is written. It keeps the proof terms the kernel accepted, builds the document from them, puts every proof to the kernel again and compares the document's ordered list of claims with a list generated apart from it from the obligations of the unit (`record_replay_inventory`, `artifact::replay_inventory`). A claim missing, added, reordered or restated between the two is an internal error and no object is written. This guards the path from acceptance to report inside one process; it does not replace a recheck in another process (TCB-RECHECK-001), and both lists come from the same obligation generator, so an obligation the generator omits is missing from both (TCB-RECHECK-004).

Nesting. The reader, the writer and the kernel each recurse once per form a document nests, so nesting is bounded at `kMaxEvidenceDepth` (256), a depth at which the kernel's check stays within a default 8 MiB stack even in a sanitized build. The deepest document any fixture's compile writes nests 133 forms. A document nested deeper is refused even when the kernel would accept it: a refusal, never an acceptance. The kernel itself bounds the depth of a term (`CoreLimits::max_term_depth`) but not of a proof term, so this bound is what keeps a recheck of untrusted evidence within its stack (`STATUS.md` "Deterministic proof artifacts").

Determinism. A document has one writing, and the compile writes definitions and entries in the order it made them, so one unit compiled with one configuration writes the same bytes every time (TCB-DETERMINISM-001). `tests/e2e/proof_evidence.sh` compiles every verified fixture twice and compares the two files.

Tests: `tests/unit/evidence_test.cpp` (a round trip of every former, the canonical spelling, every bound, truncation, versions, a changed literal, swapped hypotheses, a withheld or reordered premise, a refused definition); `tests/e2e/proof_evidence.sh` (the evidence of every verified fixture rechecks with nothing rejected, a refused fixture leaves none, and a changed literal, swapped hypotheses, a changed law instance, truncation, another format version, another kernel and an oversized file are each rejected); `tests/fuzz/evidence.cpp` with its seed corpus `tests/fuzz/corpus/evidence`; `tests/architecture/recheck_boundary.sh`; `tests/integration/installed_package.sh`, which rechecks the evidence of a compile with the installed tool; and, for `--resource`, `tests/unit/certificate_text_test.cpp` (a round trip of every former of a certificate, the canonical spelling, every bound, truncation, and a certificate checked against rechecked evidence that is its own, another's, refused, assumed or forged) `tests/e2e/resource_recheck.sh` (the tool's verdicts, refusals and usage); and `tests/fuzz/certificate.cpp` with its seed corpus `tests/fuzz/corpus/certificate`, which puts what the reader accepts to the checker.

TCB delta of this feature (Annex D.6): TCB unchanged for every claim a compile reports, since the compile still checks every obligation with its own kernel and writing the evidence changes no verdict; and TCB reduced by independent checking for a claim whose evidence a recheck has passed, which then rests on the kernel and TCB-RECHECK-001 alone rather than on the compile's path from the kernel to its report. No kernel rule, axiom, former, or change to what the kernel accepts. Transporting evidence across units, so a consuming unit rechecks rather than trusts an imported contract, is not part of this feature (TCB-XTU-010).

## 32.4 Proof-search cache

`--cppl-proof-cache-memory=<bytes>` retains canonical entries for the
translation units of one invocation. It replaces the directory and its
file operations. TCB-CACHE-006 through TCB-CACHE-009 apply to the in-memory
bytes as well. The portable reader compares the reconstructed document
byte for byte. The search reader binds its ID to the current key and
checks the origin, empty subject and absence of premises. The kernel checks
the proof anew before composition. The memory budget and FIFO eviction
affect hit rates only. No kernel rule, assumption or TCB component changes.

`--cppl-proof-cache=<dir>` keeps the answers of automation's proof search in a directory, so that a later compile asking the same question is given the answer instead of searching for it (`compiler/artifact/include/cppl/artifact/proof_cache.hpp`, `compiler/automation/include/cppl/automation/search_cache.hpp`, `compiler/driver/src/proof_cache_io.cpp`). It saves a search and never a check. Every obligation is still generated from the source, and every proof is still put to the kernel, by every compile; what a cache recalls is only a candidate the search would otherwise have had to find. `--cppl-proof-cache-stats=<file>` writes how often it was consulted, reused, refused and written to; nothing else a compile writes mentions it.

**[TCB-CACHE-006]** The proof-search cache is outside the TCB, as TCB-CACHE-002 allows. A recalled proof is used only when the kernel accepts it for exactly the goal now asked, under the definitions this compile admitted, and only when it names a strategy the search runs after its first (`recallable`); otherwise it is discarded and the search runs as though nothing had been recalled. A proof used is then checked by the kernel again, as part of verifying the obligation, exactly as a proof the search found. The worst a stale, corrupt or forged cache can do is therefore cost a search, or supply a proof the kernel accepts for the goal asked. No verdict rests on the cache, the key, the reader or the directory.

**[TCB-CACHE-007]** The SHA-256 search key covers the entry format and
version, compiler version, declared verification semantics, verifier
semantics digest (TCB-XTU-008), kernel and core versions, the goal and
all definitions it calls transitively. Portable numbering identifies
definitions by name, type and body. Their relative order of admission
is included because it can affect search order. Unrelated context
numbers are omitted. Source, language mode, target, effects and trusted
premises reach a search through the generated question and definitions.
The current kernel checks every answer, including a cache hit.

**[TCB-CACHE-008]** The reader is trusted only to reject. An entry is a proof evidence document of exactly one obligation, read with the evidence reader's bounds (TCB-RECHECK-002) from a regular file at most `kMaxEvidenceBytes` long, opened without following a link and without waiting on a pipe. It is used only when writing it again, from the goal asked, the definitions this compile admitted, this compiler's identity and the answer the entry holds, gives the entry byte for byte (`read_search_entry`). An entry of another goal, of a definition since changed, of another compiler, kernel or core, or one that is truncated, extended or rewritten, is refused and costs a search. A goal or proof calling a definition this compile does not have has no key and no entry (TCB-CACHE-004).

**[TCB-CACHE-009]** For a cache this compiler filled on the same inputs, reuse preserves verdicts, diagnostics, trust reports, interfaces, objects and evidence. Each entry holds what the search found. The test `tests/e2e/proof_cache_corpus.sh` compiles every fixture with no cache, with an empty one and with the one that compile filled, and compares every output byte for byte. A cache filled by someone else can change which proof the kernel accepted, and which recallable strategy is named as having found it, in the evidence `--cppl-emit-evidence` writes, which `cppl-recheck` checks like any other. It can also hold a proof the kernel accepts for a goal this compiler's search does not prove, so a compile may verify with such a cache and not without it: the claim is then proven by the kernel like any other, and its evidence rechecks, but the build depends on the cache to be reproduced. A build that must reproduce without one is built without one, or with a cache it filled itself. Caching is not part of the language (`SPEC.md` does not define it), so the trust report says nothing about a cache: it is not a trust category, and a claim proven with a recalled proof is proven by the kernel like any other.

**[TCB-CACHE-010]** The directory is untrusted and may be shared by concurrent compiles. An entry is written only for a proof the kernel accepted for its goal, to a partial file created exclusively beside it under a random name, and renamed over the entry once written whole, so a reader sees a whole entry or none, and a partial file is never read as an entry. Two compiles writing one key write the same bytes. A directory that cannot be created, read or written costs only the reuse: the compile verifies as it would without one. A search costs at most one bounded entry read and one kernel check within `CoreLimits` for a cache candidate. Pruning the directory remains the user's decision.

An optional `--cppl-proof-cache-limit` adds a single bounded metadata scan
before publication. The command inspects up to 65536 directory entries,
counts regular `.evidence` files, and declines to write if accounting is
incomplete. It removes only its own empty writer marker on exit. The
budget coordinates cooperating writers. A marker or concurrent change
by an untrusted process can prevent a write or invalidate the size
accounting. Neither the marker nor the byte counts supply evidence.

Tests: `tests/unit/proof_cache_test.cpp` (the key over every input, a missing dependency, the entry round trip and its recheck, every refusal, and `propose` given a forged, stale or refused answer, or one for a false goal); `tests/unit/proof_cache_invalidation_test.cpp` (from verified functions: a change to a callee's contract changes the keys of its caller's searches that use it, and a change to an unrelated function changes none); `tests/e2e/proof_cache.sh` (a miss then a hit, every entry rechecks, two caches filled alike, invalidation by an edit, and truncated, empty, extended, foreign, oversized, exchanged, rejected and false entries, a pipe, a link and a directory in place of an entry, an unusable directory, and six concurrent compiles sharing one directory); `tests/e2e/proof_cache_corpus.sh` (every fixture, TCB-CACHE-009); `tests/fuzz/proof_cache.cpp` with its seed corpus `tests/fuzz/corpus/proof_cache`; and mutations of the reader, dependency order, kernel and strategy checks, FIFO eviction and directory accounting in `scripts/test-mutations.sh`.

TCB delta of this feature (Annex D.6): none. No kernel rule, axiom, former, or change to what the kernel accepts; no change to what an obligation is or to how its evidence is checked. The key, the reader, the comparison and the directory code are trusted only to refuse, and a fault in any of them can cost a search but not make a proof the kernel refused count.

---

# 33. Versioning

Proof validity can depend on the meaning of the formal calculus and semantic correspondence rules.

**[TCB-VERSION-001]** Proof artifacts MUST identify the formal calculus version against which they are checked.

**[TCB-VERSION-002]** Checker/kernel changes that alter proof acceptance semantics MUST invalidate incompatible artifacts.

**[TCB-VERSION-003]** Changes to C++ correspondence, memory semantics, erasure rules, effect semantics, standard-library models or other proof-relevant semantic translations MUST participate in verification-artifact compatibility.

**[TCB-VERSION-004]** Version numbers alone are insufficient if two builds with the same nominal version can contain semantically different trust-critical code; reproducible identity SHOULD include content/build provenance sufficient for auditing.

---

# 34. Determinism and reproducibility

**[TCB-DETERMINISM-001]** Given identical formal evidence, checker semantics and configuration, proof checking SHOULD produce the same accept/reject result.

**[TCB-DETERMINISM-002]** Nondeterministic proof search MAY change which proof is found, but MUST NOT change what invalid evidence the checker accepts.

**[TCB-REPRO-001]** A release verification record SHOULD contain enough information to reproduce or independently audit the assurance decision.

Relevant information includes, as applicable:

```text
C++L compiler identity
proof checker identity
formal calculus identity
selected C++ standard/mode
target and ABI
semantic-model versions
solver versions when relevant
trusted-assumption closure
imported artifact identities
verification configuration
proof/certificate hashes
runtime compiler/linker identities when claiming executable preservation
```

**[TCB-REPRO-002]** Reproducibility metadata MUST NOT be mistaken for proof evidence; it supports auditability of the evidence and trust chain.

---

# 35. Trust propagation and provenance

Trust is transitive through proof dependencies.

If theorem `A` depends on theorem `B`, and `B` depends on trusted assumption `X`, then `X` belongs to the trust closure of `A` unless the dependency is eliminated by a proof independent of `X`.

**[TCB-PROV-001]** Trust dependency propagation MUST follow the actual evidence/dependency graph, not source proximity or module boundaries.

**[TCB-PROV-002]** Re-proving a theorem without a trusted dependency MAY remove that dependency only when the accepted evidence no longer references it transitively.

**[TCB-PROV-003]** Renaming, moving or reformatting source MUST NOT accidentally sever a trust dependency if semantic identity is unchanged.

**[TCB-PROV-004]** Reusing a theorem through an alias/import/re-export MUST preserve its trust closure.

**[TCB-PROV-005]** Trust closure computation MUST be cycle-safe and deterministic.

**[TCB-PROV-006]** A claim's reported trust closure MUST include every premise its accepted evidence was checked relative to. Where a closure is derived rather than read from checked evidence, as when it is joined across verified calls, the derivation is reporting TCB, and a dependency it cannot attribute to a reported claim MUST fail closed rather than be left out.

## 35.1 Trust identity

Trusted dependencies SHOULD have stable machine identities derived from semantic declaration identity and proposition content sufficient to distinguish materially different assumptions.

---

# 36. Assurance statuses and reporting integrity

Language statuses are defined by `SPEC.md`. This document defines reporting requirements.

At minimum, tooling must preserve the distinction among:

```text
PROVEN
TRUSTED
RUNTIME-CHECKED
UNSAFE
UNVERIFIED
UNRESOLVED
```

**[TCB-REPORT-001]** Tooling MUST NOT collapse these statuses into a generic `verified` indicator when doing so hides material assurance differences.

**[TCB-REPORT-002]** A `PROVEN` theorem with non-empty trusted closure MUST report that closure or an unambiguous indication that trusted dependencies exist.

**[TCB-REPORT-003]** A trusted Law MUST NOT be counted as a proven Law.

**[TCB-REPORT-004]** A runtime-checked fact MUST NOT be displayed as a universal static proof.

**[TCB-REPORT-005]** An unsafe/unverified dependency MUST NOT disappear from an assurance report merely because a higher-level function also has some proven properties.

**[TCB-REPORT-006]** Reporting code that can turn a weaker assurance state into a stronger displayed state is part of the reporting TCB.

## 36.1 Per-claim report

For each reportable theorem/contract, the trust system MUST be capable of representing:

```text
semantic claim identity
status
formal proposition identity/hash
proof/evidence identity when applicable
trusted-assumption closure
runtime-check dependencies
unsafe/unverified dependencies relevant to the claim
external/library/environment assumptions
checker/calculus identity
source/entity identity
verification metadata identity
```

## 36.2 Build-level report

A build-level report MUST aggregate without losing per-claim provenance. Counts alone are insufficient when trusted assumptions exist; each assumption must be enumerable.

In this implementation one summary of a compile is rendered twice: as the text `--cppl-trust-report` prints, and as the JSON document `--cppl-emit-trust-report=<file>` writes for tools (`compiler/driver/src/trust_report.cpp`, `DEVELOPER_GUIDE.md` 12.2). One predicate decides in both whether a claim is assumption-free, so they cannot disagree, and `e2e_trust_report_json` checks every count and both claim lists of one against the other. The document records the build its claims were established by (Annex C.1), states of each claim whether its trusted closure is empty (Annex C.5) and what it rests on, each category apart, lists every trusted law, unsafe region and runtime validation site with its status, names no trusted solver or automation because there is none (Annex C.4), states that the translation from C++ to the core every claim is relative to is trusted and not verified (7 to 17, 29; `trusted_translation`, and the text report's `Trusted translation` line), and says what is not analysed rather than counting it zero. It is written only once a compile has verified and produced its output, and a compile that does not verify removes one an earlier compile left at its path. Both renderers are reporting TCB (TCB-REPORT-006). The document also names, for each claim, the proven claims of its unit that its proof uses directly -- the proofs its evidence names, and for a contract the verified functions of the unit it calls (`proof_dependencies`, Annex C.2) -- so the proof-dependency graph is discoverable from it; the text report lists only what those bring.

The two reports identify checked proofs separately from statements.
The digest for one obligation covers the canonical portable evidence
document with that obligation's origin, subject, goal, ordered premises,
proof and reachable definition bodies. Location, display ID and search
strategy are empty in that document. The JSON graph binds each claim
to the corresponding inventory positions, which are local to the report.
A trusted premise has no proof digest. The writer, the mapping from claims
to obligations and the assembly of the graph are part of the reporting
TCB. Neither a digest nor a report authorizes proof reuse. A scheduled
project build still checks every candidate against the current obligation
(TCB-CACHE-009) and uses the ordinary interface and link checks.

The runtime AST scan is also reporting TCB. It lists possible external
boundaries in non-system syntax, including calls with no visible definition,
indirect calls, dynamic calls, Objective-C messages and assembly. It also
reports possible incoming calls as `native_entry` for external function
definitions whose Clang linkage name matches the plain name or its
underscore-prefixed form, excluding `main`. This describes an unchecked
entry route even when the definition has a proven contract. Other symbol
decorations, loader aliases and registration through pointers need not
be visible as entries. These
observations are UNVERIFIED. They neither add an assumption to a proof nor
establish that a call runs. They can include a declaration with an imported
contract. The scanner records incomplete analysis on failure or truncation.
It makes no claim about hidden system code, implicit operations absent
from that AST, or the absence of foreign code in a linked program.

A contract whose body has no path that returns normally holds vacuously, because `ensures` is owed on normal return only (`SPEC.md` CLASS-002). Both renderers list such a contract apart: the text under `Contracts holding vacuously`, with "ensures holds vacuously: no path of its body returns normally", and the document with `"vacuous": true`. A count of proven contracts therefore never passes for a statement of what such a function returns. Neither renderer says this of a body with a path that returns, even when that path cannot be reached, since nothing proves that it cannot.

## 36.3 Status provenance audit

This is the V1 audit of every code path that can give a claim a status or place it in a report category. Each row names the code path, the check that makes it fail closed, and the tests and mutation entries (`scripts/test-mutations.sh`, `MUTATION_TESTING.md`) that would notice the check missing. The audit treats every layer above the kernel as adversarial: a status is sound only if no layer can produce it without the check the row names.

**PROVEN.** One constructor produces it: `obligations::Verdict::proven` (`compiler/obligations/src/status.cpp`).

| Path | Fail-closed check | Guarded by |
| --- | --- | --- |
| Kernel acceptance | `kernel::Acceptance` has a private constructor whose only friend is `kernel::check` (`kernel/include/cppl/kernel/check.hpp`), so no layer can make one without the kernel accepting evidence. | `kernel_check_test`, `kernel_malformed_test`, `kernel_adversarial_test`, `kernel_substitution_property_test`, `kernel_proof_fuzz_test`, the `fuzz_kernel_*_replay` corpora, the Coq model (`formal_kernel_model`, 41); every kernel rule's check is a mutation entry (`reflexivity-equality` to `disjunction-shape`, `arithmetic-certificate`, `substitution-capture`, `hypothesis-binder-shift`, the `linear_builder.hpp` set, and the `float-*` set for RFC 0030). |
| Acceptance for this goal | `Verdict::proven` compares the accepted proposition with the obligation's goal made relative to exactly the premises the verdict names, and returns UNRESOLVED otherwise. An acceptance for another goal, or under unnamed premises, establishes nothing. | `unit_verdict_test`; `verdict-goal-identity`. |
| Premises | Evidence is checked relative to trusted laws only when written evidence names them (`automation::verify`, `compiler/automation/src/evidence.cpp`). No strategy supposes a trusted law. | `e2e_trust_closure`, `e2e_trusted_assumptions`, `negative_trusted_dependencies`. |
| Written evidence | A written proof, contradiction or omitted case is submitted as written. When it is refused, no strategy stands in for it, and an impossibility claim with no written evidence is never proposed. | `negative_written_proofs`, `negative_impossible_paths`, `e2e_invalid_law`. |
| Verified bodies | A body condition is proposed only once every contract it supposes is established. A recursion group is established whole, and an imported contract only through its checked record. | `unit_contracts_test`, `negative_verified_calls`; `spend-dependency-proven`, `recursion-group-established-whole`, `xtu-imported-established`. |
| Contract counts | The pipeline counts a contract proven only when every condition of it and of its recursion group is proven, and counts an imported contract apart, never as proven here (`compiler/driver/src/pipeline.cpp`). | `e2e_cross_tu`, `e2e_verified_calls`. |

**UNRESOLVED.** It is the default of every verdict, and anything that fails yields it. Every obligation that is neither PROVEN nor TRUSTED is reported as an error, so the compile fails. It then writes no object, and it withdraws any interface or JSON trust report an earlier compile left at its path. A law or verified function that produced no obligation is an internal error, and so is a written proof that produced no evidence. Guarded by the refused twin of every accepted fixture (`negative_refused_twins`, `e2e_safety_subset`) and by `trust-json-withdrawn-on-failure` and `xtu-withdrawn-on-failure`.

**TRUSTED.** Only a `trusted law` produces it. `automation::verify` gives `Verdict::trusted` to an obligation generated from a law declared `trusted`, and to nothing else. A written proof for such a law is an error. A trusted memory proposition is admitted only from a `trusted` law. The count of trusted laws must equal the count of assumptions in the trust closure, or the compile fails with an internal error, so a trusted law is never counted as proven (TCB-REPORT-003). Guarded by `e2e_trusted_assumptions`, `e2e_trust_closure` and `negative_trusted_dependencies`, and by `memory-assumption-trusted-only`.

**RUNTIME-CHECKED.** Only an explicit validation expression `validate<R>(e)` produces it (SPEC.md RUNTIMECHECK-011, RUNTIMECHECK-013). The chain has five steps:

1. The recognizer finds each validation expression and refuses it in a loop clause, outside a verified body, inside an unsafe block, or with a name that is not one unindexed refinement type of the unit.
2. The bridge reads the probe the analysis text calls as a `Call` carrying its validation.
3. Obligations model it as a call whose postcondition is `result ==> P(arg)`, over the base type it tests. A predicate whose evaluation could have undefined behavior is refused.
4. The trust closure is seeded with the site, and the site reaches every claim through verified calls and imported records.
5. Erasure requires that the runtime text calls the validator the refinement's lowering defines (RUNTIMECHECK-021, TCB-RUNTIMECHK-006).

No path turns a failure to prove into a site: an unproved refinement crossing is refused. The claim that rests on a site stays PROVEN and names the site. The site itself is reported as RUNTIME-CHECKED, never as a universal proof (TCB-REPORT-004).

- Tests: `e2e_runtime_validation`, `negative_runtime_validation`, `e2e_runtime_validation_matrix`, `negative_runtime_validation_matrix`, `unit_trust_closure_test`, `e2e_trust_report_json`, `e2e_provenance_matrix`, `lsp_verification_test`.
- Mutation entries: `validation-loop-clause`, `validation-fact-polarity`, `validation-fact-conditional`, `validation-undefined-predicate`, `validation-site-seeded`, `runtime-check-closure-through-calls`, `runtime-check-imported-closure`, `runtime-check-exported`, `runtime-check-carried-on`, `runtime-check-interface-identity`, `erasure-lowering-canonical`, `lsp-validations-recorded`, `lsp-lens-names-validations`.

**UNSAFE.** Only an `unsafe` block produces it. The bridge models the block as unknown writes to everything it can reach: every capability it can reach is revoked, and every sequence it can reach gets a new storage generation. Control may leave the block by a `return`, a `goto`, or a `break` or `continue` of an enclosing loop or switch: each exit is a path taken on an unknown condition from the block's end state, owing what that jump owes anywhere, and a value it returns is unknown within the result type (a refined record type is refused there). A computed `goto` is refused. A block in a `pure` function or in a contract clause is refused, and so is a call to a function declared `unsafe` outside a block. The closure carries the block to every claim through verified calls and imported records. A claim that rests on a block is never assumption-free, and a block the closure names that the unit does not declare is an internal error.

- Tests: `e2e_unsafe_boundary`, `e2e_unsafe_exits`, `negative_unsafe_boundary`, `negative_sequence_attacks`, `negative_sequence_generations`.
- Mutation entries: `unsafe-block-havoc`, `unsafe-names-escape`, `unsafe-revokes-capabilities`, `unsafe-revokes-call-capabilities`, `unsafe-exit-paths`, `unsafe-exit-inner-label-stays`, `unsafe-exit-inner-break-stays`, `unsafe-exit-refined-record-refused`, `unsafe-exit-computed-goto-refused`, `unsafe-block-new-generation`, `unsafe-pure-refused`, `unsafe-contract-refused`, `unsafe-call-outside-block`, `unsafe-closure-through-calls`, `unsafe-not-assumption-free`, `xtu-unsafe-through-import`, `lsp-unsafe-recorded`, `lsp-lens-names-unsafe`.

**External verified dependency (an imported contract).** A contract of another unit is used only through a record of an interface the build imports. Every check in 31.1 guards that use: integrity, format and configuration, verification semantics and verifier digest, staleness of the unit's sources, conflicting records, and cycles across units. Only a PROVEN record is exported. A claim through an imported record is counted apart, is never assumption-free, carries every category the record names, and is reported with interface provenance stated as unauthenticated.

- Tests: `e2e_cross_tu`, `negative_cross_tu`, `negative_interface_integrity`, `negative_interface_fields`, `unit_interface_test`, `unit_cross_unit_contracts_test`, `e2e_provenance_matrix`, `lsp_interfaces_test`.
- Mutation entries: `xtu-checksum-verified`, `xtu-configuration-compared`, `xtu-semantics-compared`, `xtu-verifier-digest-compared`, `xtu-stale-sources`, `xtu-conflicting-records`, `xtu-status-proven-only`, the `xtu-recursion-*` set, `xtu-import-not-assumption-free`, `xtu-provenance-stated`, `lsp-imported-contract-recorded`, `lsp-lens-names-imported-contract`.

**Library model dependency.** A trusted library summary (TRUST.md 28.1, 28.2) produces it. The closure carries the model to every claim through verified calls and imported records, and a claim that rests on a model is never assumption-free.

- Tests: `e2e_containers`, `negative_containers`, `e2e_sequence_attacks`, `negative_sequence_attacks`, `e2e_sequence_generations`, `negative_sequence_generations`, `e2e_sequence_boundaries`, `negative_sequence_boundaries`.
- Mutation entries: `library-model-closure-through-calls`, `library-model-not-assumption-free`, the `xtu-models-*` set, `lsp-models-recorded`, `lsp-lens-names-models`.

**Assumption-free.** One predicate decides it for the text and the JSON report (`driver::assumption_free`). The claim must rest on no imported record, no trusted law, no unsafe block and no library model. Runtime validation sites do not remove a claim from the category: a site adds no assumption, only the TCB obligation that the executable performs the validation (TCB-RUNTIMECHK-006). Guarded by `unit_trust_report_test` and `e2e_trust_report_json`, and by `trust-json-assumption-free-flag`, `trust-json-closure-flag`, `unsafe-not-assumption-free`, `library-model-not-assumption-free` and `xtu-import-not-assumption-free`.

**Reporting renderers.** The text report, the JSON report and the editor are reporting TCB (TCB-REPORT-006). They read the same trust closure, and a proven claim with no closure is an internal error. `e2e_provenance_matrix` pins the closure of 52 claims built to reach every kind of dependency by every path (at its source, through one call, a chain of three, a diamond, a recursion group, a unit between, in combination, and not at all) and requires the three renderers to agree on each, every dependency once and none that no path reaches.

**Fixed findings in storage, initialization and control flow.** A write
through a pointer or view could leave a caller's reference fact unchanged.
The call now invalidates every reachable alias, keeps a separate entry
value for `old` even on a const reference and refuses an embedded call
whose writes cannot be sequenced (`negative_verified_storage`).
Resolving a reference to an array could lose its element refinement.
The common write now checks the declared element type even through an
alias and a call (`negative_refined_references`). An undefined operation
folded by Clang could supply a constant index or escape checking in a
static initializer. The bridge now checks the evaluation
(`e2e_constant_indices`, `e2e_memory_safety_profile`). A message constructor
can throw before a standard exception reaches its handler. Treating the
intended exception as the only outcome lost a path (`thrown_objects.cpp`
and `negative_exception_handlers`).

**Finding, fixed.** The audit found one reporting gap. The editor named beside a PROVEN verdict only the trusted laws its own evidence named and the imported contracts it was proven through. A contract that inherited a trusted law through a verified call, or rested on an unsafe block, a library model or a runtime validation, was shown as a bare PROVEN, although the trust report named each dependency. Every obligation record now carries the claim's whole closure, and the lens and hover name each category (TCB-REPORT-002, TCB-REPORT-004, TCB-REPORT-005).

- Regression test: `a_proven_claim_names_what_it_rests_on_through_what_it_uses` in `lsp_verification_test`.
- Mutation entries: `lsp-premises-through-uses`, `lsp-models-recorded`, `lsp-unsafe-recorded`, `lsp-validations-recorded`, and the `lsp-lens-names-*` set.

**Finding, fixed: a soundness defect in the bridge.** Exhausting the sequence subset (STDMODEL-010 to STDMODEL-027) against every event, view kind, bound and call form found that a span passed to a verified call by value was not followed to the storage it views when it was a copy of a span local or a span parameter. The bridge followed a container converted to a span in the call, but a copy of a span local named no container, so the call was treated as handing over no storage:

- a span local and its own container passed by mutable reference in one call were accepted, and a callee that appends to the container and then writes through the span, itself proven, wrote freed storage (a heap use-after-free under AddressSanitizer) while both contracts were reported PROVEN (STDMODEL-016);
- a call that may write through such a span left the caller's elements, its element references and the span's own elements at their old values, so a contract stating the old value was PROVEN and false at runtime (STDMODEL-017);
- the same call could store a value outside a refined element type in a `std::vector<Positive>`, after which `0u < v[0]` was PROVEN and false (STDMODEL-027);
- a span parameter passed on to a writing call kept its elements' old values in the same way.

`handed_storage` (`clang/src/calls.cpp`) now follows a copied span to the storage the copied span designates. Every case is a permanent regression in `negative_sequence_boundaries` (`x_span_local_*`, `x_span_param_passed_on`, `c_span_local_writable_call`), and the mutation entry `span-copy-hands-storage` restores the defect and must be caught.

**Finding, fixed: a soundness defect in quantifier lowering.** A binder of a refinement type ranges over that refinement's values (`SPEC.md` FORALL-001), and instantiating it at a term owes the term's membership (8.1, REFINE-003). The bridge read a `forall` binder's type canonicalized, so `forall (Small s) { P }` with `Small = unsigned where (self < 10u)` reached the kernel as `forall u32. P`, and a law's or proof's refined parameter was quantified the same way. Where such a quantifier is a premise it states more than was written, so a law could be proven from a true premise and be false:

- `expects (forall (Small s) { twice(s) < 20u }) proves (twice(n) < 20u)`, closed by `exact bounded(n)`, was PROVEN assumption-free and is false at `n = 10`;
- `expects (forall (Small s) { s < 10u }) proves (1u == 2u)`, closed by `contradiction h(10u)`, was PROVEN assumption-free;
- a true `trusted law small_below(Small s) proves (s < 10u)` was assumed of every `unsigned`, so `1u == 2u` was PROVEN relative to it, and so was a verified function returning its argument with `ensures (result < 10u)`, whose body claimed the path `x >= 10u` impossible through a proof resting on that law;
- `Eq<Small>(20u, 20u)` was PROVEN by `refl`, an equality between values of `Small` whose operands are not values of it.

The bridge now recovers a binder's refinement from its written type, as it does a parameter's, and so the refinement an equality's operand type names. Obligation construction (`suppose_membership`, `compiler/obligations/src/generate_propositions.cpp`) states each refined binder's and parameter's membership as a premise after its group of binders, by the one membership a refined function parameter uses (`refinement_membership`), so an instantiation states the membership its term owes and the kernel checks the evidence for it; an unrefined binder states nothing, so no other proposition changed. `Eq<R>` at a type that carries a refinement owes the membership of both operands (`SPEC.md` DEP-007). No kernel rule, axiom or assumption was added; the verification semantics is `cppl-verification-4`. Every case is a permanent regression in `negative_quantified_propositions` (`refined_binder_*`, `refined_parameter_*`, `refined_formal_equality*`) and `unit_quantified_propositions_test`, with valid uses proven in `e2e_refined_quantifiers` and its refused twin. Mutation entries: `refined-binder-membership`, `refined-parameter-membership`, `forall-binder-refinement-kept`, `equality-operand-refinement-kept`, `formal-equality-refinement-owed`.

**Finding, fixed: a soundness defect in contract projection.** Inside a postcondition `old(e)` is the entry value of `e` (`SPEC.md` 11.4), and the formal form takes precedence over any C++ entity spelled `old` (WORD-001, WORD-007, as it already did for `Eq<T>` and `self`). Entry values were not implemented, and `old` was refused only when no declaration of it was visible, through Clang's undeclared-identifier error. With `pure unsigned old(unsigned v) { return v; }` in scope, `verified void bump(unsigned& x) expects (x < 10u) ensures (x == old(x)) { x = x + 1u; }` was read as a call to that function, a claim that `bump` leaves `x` unchanged, and was PROVEN assumption-free while the program changes `x`. The projection was made to refuse the form wherever a postcondition writes it, unless `::` or `.` makes it a qualified name or a member, before Clang resolves anything. Regressions: `old_shadowed_by_function` and `old_forms_in_postconditions` (after an implication, as an argument, under a quantifier, spaced from its parenthesis, written by a macro); a function named `old` used in code that runs, a precondition, a Law and, qualified, a postcondition stays ordinary C++ in `conformance_contextual_identifiers`. Entry values have since been implemented (13, "Entry values, as implemented"): each form is now read as the entry value, the same programs are refused by the kernel because each claim is false of it, and the regressions run in `negative_entry_values`, with `entry_wrong_claim` adding a reference parameter and a member the body changes while the contract claims them unchanged. Mutation entries: `entry-values-word-unqualified`, `entry-values-written-for-clang`, `entry-values-read-at-entry`.

**Finding, fixed: a soundness defect in void postconditions.** A postcondition is stated over the parameters and then `result`, whatever the result type, and a quantifier's binders stand after them. A void function's clause names no `result`, so its projection takes the parameters alone, and its first binder stood where `result` is read. Obligation construction then instantiated that binder at the one value a void result has: `verified void ignore(int x) ensures (forall (bool k) { k == false }) {}` was PROVEN assumption-free. Elaboration now moves each binder of a void function's postcondition one past the result's position (`leave_result_position`, `compiler/elaboration/src/elaborate_contracts.cpp`); a non-void postcondition is unchanged. Regressions: `void_result_binder` and `void_result_binder_through_reference` in `negative_quantified_propositions`, with a void function's quantified postcondition proven in `e2e_entry_values`. Mutation entry: `void-postcondition-result-position`.

**Finding, fixed: a soundness defect in value-initialization of class templates.** Value-initializing an object runs a constructor its class declares, so the bridge refuses a class that declares one and otherwise gives each member its zero (TCB-OBJ-010). libclang does not list the members of an implicitly instantiated specialization under its cursor, so a specialization of a template with `Cell() : value(7), spare(0) {}` looked like one without a constructor. A function returning the member of a value-initialized `Cell<unsigned>` was PROVEN to return 0, and returned 7. The constructors, copies and destructor of such a specialization are now read from its template (`class_members` and `record_methods` in `clang/src/cursors.cpp`). Released 1.1.0 has the defect. Regression: `class_template_storage.cpp` and its refused twin in `negative_refused_twins`; mutation entry `class-template-members`.

**Finding, fixed: a soundness defect in cast refusal.** A static, C-style or functional cast was refused only as a downcast or as a conversion to or from a pointer (`converting_cast`, `clang/src/refused_casts.cpp`). libclang gives a cast the type of the expression it forms, which for a cast to a reference is the type referred to. `(unsigned long long&)v[0]` of an `unsigned` element, a reinterpret_cast, was therefore lowered as the value conversion of the element. `ensures (result == 0u)` over the result's high half was PROVEN assumption-free, and the program returned 7. The same held for that cast written through an alias, `decltype`, an alias template, or a template parameter instantiated at a reference. `(unsigned&)k` of a `const` local, a const_cast, was refused only by the use it was then put to. The written type of such a cast is now read from its tokens and from what the names in it declare (`written_type`). Each of these is now refused:

- a cast to a reference to another type, as storage of another type (DEFINEDBEHAVIOR-012, EDGECASE-023);
- a cast whose written type is not read and whose operand has another type, on the same grounds;
- a cast that removes const or volatile from what it refers to, as a const_cast (EDGECASE-022).

A cast whose operand Clang converts first, such as `(const unsigned long long&)x`, binds a temporary of the referred type, so its operand already has that type and it stays a value conversion. Each specification is stated for Clang as a function the same scan reads, so the refusal holds there too: in a precondition, a postcondition, a loop invariant, a law, a refinement's predicate and a proof's proposition. A refused law, predicate or proposition now names the cast in its note, where before it said only that it produced no value. Regressions: `wider`, `aliased`, `aliased_functional`, `declared`, `through_macro`, `through_name`, `as_signed`, `as_level`, `template_alias`, `widened`, `unconst_reference`, the accepted `converted`, and the specification unit `specified.cpp`, all in `negative_casts`. Mutation entries: `reference-cast-read`, `reference-cast-unread-name`, `reference-cast-qualifier`, `law-refusal-reason`, `predicate-refusal-reason`, `proposition-refusal-reason`.

**Finding, fixed: a soundness defect in the reading of operands.** An expression that stands in a type, a qualifier or a template argument list is no operand of the construct that writes it (`SPEC.md` EXPR-031). libclang lists it beside the operands, before them where the type stands before them, and the bridge took the first expression it was shown for a cast's operand. It also took a construct libclang exposes no kind of, such as `decltype(x)()` or a type trait, for a node Clang adds around an expression, and read the expression in its type as its value:

- a function returning `static_cast<decltype(x)>(y)`, `decltype(x)(y)` or, with `template <int N, class T> using Pick = T;`, `(Pick<7, int>)y` was PROVEN to return `x`, `x` and 7, and returned `y`;
- a call of a member function on `static_cast<decltype(x)&&>(y)` was PROVEN to write `x` and to leave `y` as it was;
- `decltype(x)()`, which is 0, was PROVEN equal to `x`, in a body, a Law, a pure function, a condition, an argument, an index, a member's initializer and as a value of a refinement type;
- in a member function, `decltype(other)::own` was read, bound and written as the member of `other`, not of the object the function runs on;
- `__is_integral(decltype(x))` was PROVEN to be `x != 0`, a reference bound to `decltype(x)()` to designate `x`, and `typeid(decltype(static_cast<const Shape&>(c)))` to name the class of `c`;
- the memory-safety profile of 1.2.0 development builds certified a division by `decltype(x)()` and one by `__is_floating_point(decltype(x))` where only `x` was tested, and took `decltype(y) x;` and `Pick<7, int> x;` for initialized, so that `return x;` and a dereference of a pointer declared so were Checked.

The operands of each construct are now read as section 9 states, in contracts, bodies and the profile's lowering alike; `T()` of a scalar type is its zero, and each other construct of no exposed kind is refused by name. A name that stands in a type is no longer passed over where only its appearance counts, so a ghost named there by code that runs is refused (GHOST-002). Released 1.1.0 has the defect: it accepts 30 of the 35 false claims of `negative_written_types`. Regressions: `negative_written_types`, `e2e_written_types`, `ghost_in_a_type` in `negative_ghost_state`, `written_types.cpp` and `written_types_undefined.cpp` in `e2e_memory_safety_profile`, and `unit_written_operands_test`. Mutation entries: the `written-type-*` set, `ghost-name-in-a-type`, `resource-unexposed-operand`, `resource-unexposed-value`.

**Finding, fixed: a soundness defect in the identity of declarations.** A proof, a contract and a call were keyed by Clang's USR, and two declarations can carry one USR (section 9, "Declaration names"). Of two such declarations one was verified and stood for both:

- of two overloads told apart by an `enable_if` attribute, both `verified` with one contract, the second body was never checked: a function returning 2 was PROVEN to return 1;
- a call that overload resolution gives to the overload that is not `verified` was PROVEN by the contract of the one that is, and so was a call to a member of a class template that is not `verified` and is told apart from a verified member by a trailing requires-clause;
- of the specializations of one function template for two closure types of one scope, the second was dropped before it was checked and a call to it read as a call to the first: `size_of<decltype(two)>()`, which is 16, was PROVEN to be 1;
- of the specializations of a function template, or of the members of a class template, for two local classes of one name in one inline function, one was checked and the body of the other never.

Each declaration is now named apart and checked against its own contract, and a call is proven by the contract of the declaration it runs. Two verified overloads of one USR, which were refused as one function with two contracts, and two verified members told apart by a requires-clause, which were refused as not found, are each proven. Released 1.1.0 has the defect: it accepts the overloads, the closure types and the local classes of a function template; it verifies no member of a class template, so the members were accepted by 1.2.0 development builds only. Regressions: `negative_declaration_names`, whose six claims the compiler before this change accepts with the program returning 26 and 2, `e2e_declaration_names` and `unit_declaration_names_test`. Mutation entries `declaration-name-*`.

**Finding, fixed: a soundness defect in the reading of explicit specializations.** A specialization of a verified function template was paired with the contract instantiated for its list of template arguments, and libclang reports an integral argument by its value without its type, so `width<2>` and `width<'\2'>` of `template <auto V>` carry one list. An explicit specialization the program writes for `width<'\2'>` and does not mark `verified` was taken for an instantiation of the verified template, checked against the contract instantiated for `width<2>` and counted as PROVEN:

- a body returning 4 was PROVEN to return `sizeof(V)`, which is 1 for it;
- a verified caller was PROVEN by that contract, where an expression names the specialization and where only the body instantiated for another template does.

A specialization the program writes is no instantiation of its template now. One marked `verified` is checked against the contract written on it, and one that is not states no contract, so a verified function calling it is refused as one calling any other function that states none. Two specializations libclang reports with one list, which were refused, are each checked against their own contract. Released 1.1.0 has the defect: it accepts both claims. Regressions: `negative_specialization_arguments`, whose two claims the compiler before this change accepts, `e2e_specialization_arguments` and `unit_specialization_kinds_test`. Mutation entries `explicit-specialization-*`.

**Finding, fixed: a soundness defect in the selection of declarations by offset.** The declarations a unit marks, its verified functions, its refinements and their predicates, are named to the bridge by their offsets in the unit's text, and the bridge read the offset of every declaration it met as an offset of that text. A header the unit imports as a module stays out of the text, so a declaration of it has an offset of its own file. The plain alias `Raw` of `int`, standing in its header at the offset the unit declares the refinement `Positive` at, was read as that refinement: the contract `result > 0` of a function returning its `Raw` parameter was PROVEN from a predicate no caller owes, and the program returned the -1 it was passed. The bridge likewise selected a function of such a header that stands at a marked offset. A declaration of another file now has no offset of the unit and is none of those the unit marks; a declaration a macro of the unit expands to stands where the macro is expanded, as before. Released 1.1.0 has the defect: it accepts the program. Regressions: `negative_imported_offsets`, whose program the compiler before this change accepts with the program returning 255, `e2e_imported_offsets` and `unit_imported_offsets_test`. The program of the script collides only where the text the preprocessor writes for the unit puts `Positive` at the offset of `Raw`, which was measured on macOS; `unit_imported_offsets_test` states the collision at the bridge with offsets it computes itself, on every platform. Mutation entries `offset-of-another-file`, `offset-at-macro-expansion`.

**Findings, fixed: completeness and diagnostics.** None of these could produce a false PROVEN; each refused a program without saying why or where, and the first two are refused, on purpose, with a diagnostic of their own.

- One container handed to one call as two writable spans or data pointers was refused only with the internal message "malformed mutation version". It is refused where the call is made, as an element passed beside a view is: one storage written through two arguments of one call has no single post-state (STDMODEL-017). The same container through two views, a span local beside its own container, and one span parameter passed twice are each refused for that reason (`x_two_writable_same`, `x_two_writable_same_elements`, `x_two_writable_span_local_and_container`, `x_two_writable_span_parameter_twice`); two distinct containers are accepted (`x_two_writable_distinct`). Mutation entries: `call-two-writable-views`, `call-span-parameter-written-twice`.
- A call statement that creates a temporary destroyed at the statement's end, such as a container bound to a `const` reference parameter, is refused unless the call is a mutator of a modeled sequence, with its own diagnostic rather than as an unmodeled `UnexposedExpr` (STDMODEL-023). A container copied into a by-value parameter is the parameter itself, whose destruction runs none of the program's code (CLASS-020), so the statement is modeled like a call whose result initializes a local, and the caller's container is unchanged by it (the `vector_kept_copy_call__*` and `vector_kept_copy_statement__*` cases; claims that it changed are refused in `placement_copy_call_statement` and `placement_copy_call_statement_span`). Regression: `placement_temporary_call_statement`; mutation entries `call-statement-temporaries-mutator-only` and `passed-object-temporary-kept`.
- A refused subscript at a constant index had no source location: the bounds obligation took its location from the index, which the bridge folds to a constant. It now takes the subscript's statement, and the matrix tests require every refusal to carry a location.

Refusals left as they are, each fail-closed and each a completeness limit rather than a defect: a symbolic index into a by-value `std::array` parameter, `std::array<T, 0>`, a call statement whose argument is a moved-from container, and a string element read from a literal initializer, which STDMODEL-013 models by its length only. The runtime validation matrix found four more of the same kind: a validation of an element itself rather than of a local holding it, a loop condition joined by `&&`, a predicate taking a remainder even by a nonzero constant (RUNTIMECHECK-020 reads `%` as an operation C++ defines only under a condition), and a contract comparing two `bool` values, which C++ promotes to `int`.

**What stays trusted.** This audit checks the layers between the kernel and the reports. It does not verify them: the Clang bridge, elaboration and obligation construction remain correspondence TCB (7 to 17), and only the kernel's checking judgment is mechanized (41).

## 36.4 V1 closure audit

Adversarial audits of the verified subset, run against the release candidate's compiler, each looking for a claim reported PROVEN that is false at runtime. Every defect below was reproduced by a program whose contract was reported PROVEN and whose run computed something else, and each is fixed with permanent regressions and a mutation entry that restores it and must be caught. None was in the kernel: each was in the correspondence layer, where the program's meaning is stated to the kernel (7 to 17).

- **A call that may write through a span left other caller storage stale.** Only places formed from the span's own container or span parameter were made unknown after the call, although a span parameter, or a span over a container a reference designates, may view any storage the caller reads by another name: another span parameter, a reference parameter, a member of the object, a vector held by `const` reference. A contract stating the old value was PROVEN and false. A span of non-const elements handed to a call now makes unknown every place a pointer to non-const would (STDMODEL-017, VERIFIED-040). Regressions: `x_view_write_*` in `negative_sequence_boundaries`, accepted twin `x_view_write_keeps_local`; mutation entry `call-writable-span-havocs-pointees`.
- **An unsafe block that wrote through a span local left the vector it views as it was.** The block named only the span, so only the span was reached, and a fact read from the vector before the block held after it (TCB-UNSAFE-002). A view an unsafe block reaches now reaches the container it views, which takes a new storage generation. Regression: `sequence_attack_view_across_unsafe` in `negative_sequence_attacks`, accepted twin `read_before_unsafe`; mutation entry `unsafe-reaches-viewed-container`.
- **An element passed by reference beside its container passed by mutable reference was a use after free in verified code.** A callee taking `std::vector<unsigned>& w` and `const unsigned& x` that appends to `w` and then reads `x` is proven on its own, and a verified caller passing `v` and `v[0]` was accepted, so the callee read freed storage (AddressSanitizer: heap-use-after-free) while every contract was PROVEN. The call is now refused where it is made, as a view beside its own container already was (STDMODEL-016). Regressions: `x_element_beside_growing_container` and `x_element_reference_beside_growing_container` in `negative_sequence_boundaries`, accepted twin `x_element_beside_read_container`; mutation entry `call-element-beside-reallocatable-container`.
- **Through one pointer, a constant index was kept apart from a symbolic one.** `p[1] = 1u; p[j] = 5u; return p[1];` was PROVEN to return 1, assumption-free, and returned 5 for `j == 1`. The alias rule for two places of one pointee decided by path alone, where the same rule for an array already treated a symbolic index as possibly any element (RFC 0014 §4). It now does so for a pointee too. Regression: `memory_capability_constant_and_symbolic_index` in `negative_memory_capabilities`, accepted twin `constant_index_kept`; mutation entry `deref-symbolic-index-overlaps`.
- **A destructor that ran at a scope exit had no effect in the model.** A local of an aggregate type whose class provides a destructor was modeled as plain data, and the destructor, which runs where the local's lifetime ends, was never accounted for. A destructor writing the storage a reference parameter designates left `ensures (out == 5)` PROVEN, assumption-free, and false, through a validation as well as a static check (CLASS-015). A record type with a user-provided destructor is now not a modeled type in a verified body; a defaulted or deleted destructor runs no user code and is still modeled. A user copy or move constructor was already refused wherever a verified body would run one. Regression: `methods_destructor_effects` in `negative_verified_methods`; the erasure fixture `refinements.cpp` no longer gives its tracked type a destructor; mutation entry `record-user-destructor-unmodeled`. A destructor marked `verified` has since been modeled where it runs (TCB-OBJ-012): each run is a verified call, verified against its contract with the same storage limits as any member function, so it writes no reference parameter's storage and a claim resting on unsafe code it runs is reported so, through the call; a member's or a base's destructor running code is refused, and every other destructor stays unmodeled.
- **A refinement written as a template argument of a user template was silently read as its base type.** `hold<Positive>(-5)` verified an instantiation in which a `Positive` local held -5, and `Box<Positive> box{raw}` in a verified body charged nothing for its member. No false contract followed, since the refinement was invisible on both sides, but a crossing nobody proved was accepted (RUNTIMECHECK-013, STDMODEL-020). Such an argument is now refused where it is written, through an alias too; the sequence model still states refined elements of a `std::vector` or `std::string`. Regressions: `a_function_template_at_a_refinement`, `a_class_template_local_at_a_refinement` and `a_class_template_alias_at_a_refinement` in `negative_refinement_types`, accepted twin `a_class_template_local_at_the_base_type`; mutation entries `template-argument-refinement-use-site`, `template-argument-refinement-verified-body` and `template-argument-refinement-through-alias`.

- **A signed index proven only below the extent named an element before the array.** The bound a subscript owes was stated as `i < n` at the index's own type, which for a signed index holds of every negative value, so `a[i]` with only `i < 4` known, a negative constant `a[-1]`, and the same through a member array, the implicit object's member array, a pointer under `readable(p, n)`, an element in a condition and an arm of a selection were all accepted. `Slots s{7, {1, 2, 3, 4}}; s.items[i] = 0; return s.first;` was PROVEN to return 7, assumption-free, and returned 0 for `i == -1`, the write landing on `first`. A subscript through `operator[]` of `std::array`, a vector or a span converts its index to the unsigned size type, which no negative value survives, and was not affected. The bound is now `0 <= i && i < n` for a signed index, stated where the path walk owes every element bound (`compiler/obligations/src/contracts_conditions.cpp`), and a contract recorded under the semantics before it may rest on the missing half, so it is `cppl-verification-8`. Regressions: `negative_negative_indices`, one refused program per subscript form with accepted twins stating `0 <= i`, and `nth` in `e2e_member_storage`; mutation entry `element-bound-signed-lower`.

A second pass attacked each fix above with variants its regressions did not cover. It found three more in the bridge, each fixed the same way:

- **A refinement spelled through `decltype` or an alias template was read as its base type.** `forall (std::type_identity_t<Small> s)`, `decltype(mk())` and `std::remove_cv_t<Small>` reached the alias chain's end at a template parameter or at no declaration, which was read as no refinement. A premise so lowered ranged over every `unsigned`, and a contradiction proved `1u == 2u`; a true trusted law over such a parameter was assumed of every value, and a contract stating `result < 10u` was PROVEN while the program returned 42 (FORALL-001, STDMODEL-020). Such a spelling is now refused wherever a refinement is read. Regressions: `a_binder_through_an_alias_template`, `a_binder_through_decltype`, `a_trusted_parameter_through_remove_cv` and `a_local_through_an_alias_template` in `negative_refinement_types`; mutation entry `hidden-refinement-spelling-refused`.
- **A refinement still reached a user template by a default template argument or through `decltype`.** `template <class T = Positive>` used as `Dflt<>`, and `Box<decltype(p)>` with `p` a `Positive`, held unproved values. Both are refused. Regressions: `a_class_template_defaulting_to_a_refinement` and `a_class_template_at_decltype_of_a_refined_name`; mutation entries `template-argument-default-refinement` and `template-argument-decltype-refinement`.
- **An unsafe block that named one element or member reached only that place.** From an element's or a member's address, pointer arithmetic to a sibling is valid C++, so `(&r)[1] = 9u` with `r` a reference to `v[0]` left the fact read of `v[1]` before the block standing, and a contract on it was PROVEN and false; with a `std::vector<Positive>`, a write of 0 left the content invariant standing (TCB-UNSAFE-002, TCB-UNSAFE-003). A place an unsafe block reaches now reaches every place of the same object, a view the container it views, and an unsafe block that reaches a container whose element type is refined is refused. Regressions: `sequence_attack_sibling_across_unsafe` and `sequence_attack_refined_elements_across_unsafe` in `negative_sequence_attacks`; mutation entries `unsafe-reaches-whole-object`, `unsafe-reaches-viewed-container` (re-anchored) and `unsafe-refined-container-refused`.
- **A call to a function with unsafe code changed only what it was handed.** The two entries above follow what a call hands over, and an unsafe block may write whatever code outside its function can reach. With a verified `tick` whose block increments the global `counter`, `const unsigned before = x; tick(); return x == before;` was PROVEN to return true for a `const unsigned& x` and returned false for `counter`; an index proven in bounds before such a call read past its array; and a local whose address a callee had kept was PROVEN to hold what it held before the next call (TCB-UNSAFE-002, TCB-UNSAFE-004). The claims rested on the block and were false. A call that runs unsafe code, wherever it runs, now changes what an unsafe block at that point would, storage handed to unsafe code stays reachable for it, and a capability of the contract does not outlast such a call. Regressions: `negative_unsafe_reach`, with its accepted twins; mutation entries `unsafe-call-*`, `unsafe-returned-object-held`, `unsafe-moved-container-held`, `unsafe-class-parameter-held`, `unsafe-unmodeled-parameter-held`, `unsafe-constant-object-kept`, `unsafe-mutable-member-written` and `unsafe-local-made-anew`.
- **A specialization of a verified function template that only an instantiated body used was never verified.** Specializations were found from the expressions of the written program, which do not include an instantiated body: `f<int>` used only by `g<int>`, or only by a class template's destructor, was neither verified nor refused, while the contract of `f` was reported PROVEN for the specializations that were found and `f<int>` returned 1 against `ensures (result == 0u)` (TEMPLATE-001). Every specialization the unit references is now found through Clang's index of its implicit instantiations and verified, and a unit whose instantiations cannot be enumerated is refused. Regressions: `through_another_template`, `through_a_destructor` and their twin in `negative_template_identity`; mutation entries `template-specializations-indexed` and `template-index-resolves-specialization`.
- **A caller kept what it knew of a `const` argument across a call to a function with unsafe code.** The caller modeled a call by the callee's signature, and an unsafe block in the callee may write through a `const` reference by `const_cast`: `unsigned a = 5u; poke(a); return a;` was PROVEN to return 5 and returned 9, and so did a call through a verified function relaying the argument, and a callee whose contract said `result == x` was read at the value before the call. The claims were reported as resting on the block, never assumption-free, and were false. A call to a function that may run unsafe code, directly, through a function it calls, or as another unit's interface records it, is now modeled as writing every reference, pointer and view it hands over (TCB-UNSAFE-004), and the verification semantics is `cppl-verification-5`. Regressions: `negative_unsafe_callees`; mutation entries `unsafe-callee-writes-const-references`, `unsafe-callee-through-calls`, `unsafe-callee-from-interface` and `unsafe-callee-temporary-post-state`.
- **A call to a function with unsafe code, nested in an expression, kept the `const` argument it was handed.** The fix above follows a call's effects where the call stands as a statement, an initializer or an assignment of its own; a call nested in a larger expression has none, so `unsigned seen = peek(a) + 1u; return a;`, with `peek` writing `a` by `const_cast`, was PROVEN to return 5 and returned 9, and a call in a condition, or a member call inside an expression, was accepted the same way. The claims rested on the block and were false (TCB-UNSAFE-004). Since default arguments are verified at the call that relies on them, a default calling such a function was read the same way: `unsigned v = peek(3u)` as a default made a caller relying on it read `v` as 3, where the call returns 9. Such a call is now refused anywhere but in a position of its own, as a mutating call already was, a default argument included. Regressions: `call_inside_an_expression`, `call_in_a_condition`, `member_call_inside_an_expression` and `call_in_a_default_argument` in `negative_unsafe_callees`; mutation entries `unsafe-callee-call-sequenced` and `unsafe-callee-default-argument-sequenced`.
- **An `if` with an init-statement was lowered with the init-statement as its condition.** libclang lists an `if`'s init-statement as its first child, where the condition otherwise stands, and the lowering read whatever stood there as the condition: `if (y == 7u; above(x)) { y = 0u; } return y;` was PROVEN to satisfy `ensures (result == 7u)` and returned 0. An `if` whose parenthesized head holds an init-statement, decided from its tokens, is refused by name, and so is a `switch` with one, which libclang does not list at all. Regression: `if_initializer_read_as_condition` in `negative_verified_paths`; mutation entries `if-init-statement-refused`, `init-statement-detected` and `switch-init-statement-refused`.
- **A call statement holding a scalar temporary was refused.** A call written as a statement whose argument was a temporary bound to a `const` reference, `store(o, a + 1u);`, stood inside the node Clang adds to destroy temporaries, and only a container mutator was modeled there. A temporary whose destruction runs no code of the program's has nothing to model, so such a call is now the call it holds; one whose temporary runs a user-provided destructor, a container's included, is refused as before (STDMODEL-023). Regression: `scalar_temporary_call_statement` in `negative_unsafe_callees`; mutation entry `call-statement-silent-temporaries`.

The final cross-feature sweep, run from the release commit, found one defect of the trust report rather than of a verdict, fixed the same way:

- **A write of a `std::array` element was counted free of assumptions.** That `operator[]` designates element `i` is what the std::array model trusts of the library (TCB-LIB-007). A body that read an element through it was listed as resting on that model, but one that only wrote an element of a `std::array` member, of the implicit object, of an object a reference designates or of a struct local, was not, and neither was any claim resting on it: a stack's `push`, writing `items[size] = value`, was reported PROVEN and assumption-free, and so was a caller of it. The claims were true; what the report said they rest on was not, against TCB-LIB-010, and a verification interface recorded such a contract without the model, so a unit importing it left the model out of its own closure too. The one write now records the model wherever it resolves a `std::array` subscript (`written_local` in `clang/src/writes.cpp`), and a contract recorded before it may rest on the model without naming it, so it is `cppl-verification-9`. Regressions: the writes of `std::array` elements in `e2e_member_storage`, and the closure of `Shelf::push` and of every claim resting on it in `e2e_v1_sweep`.

---

# 37. Strict assurance policies

A toolchain MAY provide policy modes that reject otherwise valid programs because their trust posture does not satisfy a deployment policy.

Examples include policies requiring:

```text
empty trusted-assumption closure
no unsafe regions reachable from selected claims
no unverified foreign dependencies
no directly trusted solver results
no unresolved obligations
reproducible proof artifacts
specified compiler/toolchain identities
```

**[TCB-POLICY-001]** Policy rejection MUST NOT change theorem semantics.

**[TCB-POLICY-002]** A policy mode MUST NOT relabel `TRUSTED` as `PROVEN`; it may only accept/reject based on the existing trust graph.

**[TCB-POLICY-003]** Policy configuration affecting acceptance MUST be included in audit/reproducibility metadata.

## 37.1 The memory safety profile

The memory safety profile (RFC 0031) is a policy mode of this kind with a claim
of its own. `cppl --cppl-profile=memory-safe` and `--cppl-profile=memory-safe-strict`
select it, and of several named the strongest governs (MSP-001, MSP-005). It
changes no theorem and no status (TCB-POLICY-001, TCB-POLICY-002): it refuses
a compile, or reports a claim about it, from what the compile already
established and from the runtime domain it reads. The policy, each policy
requested, the claim and each unit's library-model configuration (TCB-LIB-017)
are recorded in the trust report, in the text section
"Memory safety profile" and in the JSON member `memory_safety` of report
version 2 (TCB-POLICY-003). Without a profile nothing is read or written for
it, and the JSON report stays version 1 (MSP-004).

For a profile link with multiple source inputs, the driver checks the
definitions the linker may merge before deciding the claim (MEM-043).
It asks Clang for textual LLVM IR of each runtime input at `-O1` with
LLVM passes disabled so that inline bodies are visible. It relies on
Clang to represent the definitions of those inputs and on `UnitCode`
and `Meanings` to preserve the relevant operations, constants, linkage
and exception handling when comparing them. The check rejects an
unreadable module, a driver answer over 4 MiB or a shared definition
without equal meanings. A comparison supplies no proof of memory safety.
It covers the source units of that command. Separate object links use
the implementation binding checks of section 31.

The claim is one of Checked memory safety, Conditional, Unchecked and Rejected
(MSP-038), and is the weakest of what each runtime-bearing definition, each
dependency declared in the domain and each exclusion establishes: a part is
never promoted by aggregation or linking (MSP-039). A function of external
linkage in a modular claim or a shared library is an open entry point and keeps
the claim at most Conditional (MSP-042); only an executable is closed.
`memory-safe-strict` refuses every program-specific dependency: a function
declared `unsafe`, an unsafe block a definition reaches, a trusted law, a
manually asserted library model and a contract imported from another unit that
no binding validates (MSP-027, MSP-044, MSP-053).

What the claim rests on:

- **The runtime-domain scan** (`clang/src/runtime_domain.cpp`) is part of the
  source-to-core correspondence TCB (section 7). It reads, with libclang and
  for the target, language mode and configuration files the driver compiles
  with, the program Clang compiles for each unit, and lists every function
  definition, every variable of static or thread storage duration whose
  initialization or destruction may run code, every explicit instantiation
  definition and every namespace-scope `asm`. It omits only what runs nothing:
  templates no one instantiates, `consteval` functions, constant-initialized
  variables of trivially destructible type, and inline functions of system
  headers, which are emitted only where a listed definition refers to them. A
  declaration it cannot classify is listed and refused. A definition it failed
  to list would be outside the claim, so each omission rule is tested
  (`e2e_memory_safety_profile`) and held by a mutation row.
- **The closure** refuses what it cannot account for: a link input, an option
  that changes what is linked or where the program starts, an option that has
  the compiler emit instrumentation or load a plugin, a forced include, a
  precompiled header or a module, a response file, a configuration file the
  driver reads, the environment variable by which the driver edits its
  arguments, a unit compiled as a language the profile does not read and a
  header compiled on its own. A command that hands its arguments to Clang
  unread or compiles nothing is refused under a profile rather than run
  without it. Library evidence that binds a link input (RFC 0032 CLI-030) is
  not yet consulted, so each is refused.
- **The interface record** (`compiler/artifact/src/interface_profile.cpp`,
  `compiler/driver/src/profile_artifacts.cpp`) is part of the artifact and
  reuse TCB. A verification interface a profile compile writes records its
  policy, claim, scope, baseline, definitions with their outcomes and its
  program-specific dependencies (`SPEC.md` MEM-053); one written without a
  profile records none. The reader refuses a record whose claim is stronger
  than its parts, and a compile under a profile refuses an imported interface
  written under a weaker policy, one with no record counting as ordinary
  (MEM-054). The record is the producing compile's decision, read as untrusted
  input like the rest of the interface (TCB-XTU-005): it is checked for
  consistency, not decided again, and it is relied on only to admit an
  interface whose policy is no weaker than the importer's.
- **The baseline** is versioned and enumerated in every claim (MSP-052),
  version 1 naming nine assumptions: the logical kernel and formal core; the
  resource certificate checker; the source-to-model correspondence, this scan
  among it; erasure; the C++ runtime's startup and teardown; the native
  toolchain; load-time binding; sequential execution; and the hardware. The
  resource checker is the checker TCB-CAP-001 places in the end-to-end TCB for
  memory claims, and the storage model it checks is held to TCB-MEM-001 to
  TCB-MEM-005. The compile covers a definition only through the standalone certificate
  described next. Every other runtime-bearing definition is refused by name as not
  modeled, which is not a finding that it is unsafe (MSP-003); a function whose
  program was lowered and which the resource calculus refused, or which calls
  one so refused, is refused as modeled and checked, naming the rule, and that is
  not a finding that it is unsafe either, the calculus being incomplete
  (`SPEC.md` MEM-037). The note is diagnostic text: no verdict rests on it.
- **The standalone certificate** (`compiler/driver/src/resource_gate.cpp`,
  `clang/src/resource_admission.cpp`) is produced for a free function with scalar
  by-value parameters, automatic scalar storage, references and pointers to its own
  locals, straight-line code and branches, in at most 512 nodes. The scan reads the
  erased text that Clang compiles and compares its digest and target. The logical
  obligations are proven by the kernel, the certificate and its evidence are written
  and read again, and only the acceptance of the resource checker without an
  assumption counts as coverage. A callee, a contract, a loop, an exception, dynamic
  storage, Objective-C++ and ordinary input that Clang preprocesses again are outside
  it. What is trusted is the source-to-model correspondence of the lowering
  (TCB-RES-002). The certificate belongs to one compile: it is neither exported nor
  bound to an object file.

---

# 38. Security-sensitive trust failures

A defect is trust/security-sensitive when it can cause any of the following:

```text
invalid core evidence accepted
wrong source proposition proven as though it were the intended one
required obligation omitted
stale logical version reused after mutation
invalid memory capability granted
incorrect alias disjointness assumed
trusted assumption hidden or dropped from closure
trusted result displayed as independently proven
unsafe/unverified behavior displayed as verified
invalid proof artifact/cache entry reused
proof certificate accepted without required checks
runtime validation erased or bypassed
proof-only state affects runtime behavior
runtime-bearing source erased incorrectly
verified source and compiled runtime source diverge
native ABI differs from the guaranteed erased ABI
wrong cross-TU metadata bound to a declaration
wrong representation state partition used in proof
compiler/library/environment assumption hidden from an executable-level claim
```

**[TCB-SEC-001]** Such defects MUST be handled under the project's security policy when they can cause a false assurance claim or materially hide its trust dependencies.

**[TCB-SEC-002]** Denial of service, poor diagnostics or proof incompleteness are not automatically soundness bugs, but MAY still be security bugs under `SECURITY.md`.

**[TCB-SEC-003]** A change that turns a fail-closed case into acceptance without adding sufficient checked semantics requires trust review.

---

# 39. TCB growth and change policy

Trust expansion is a first-class design change.

**[TCB-CHANGE-001]** Any change that adds a component, rule, assumption source, direct solver dependency, cache-trust mechanism, semantic shortcut, representation model or runtime equivalence dependency to the TCB MUST be explicitly identified in review.

**[TCB-CHANGE-002]** The preferred direction is:

```text
trusted implementation
    ↓
independently checked evidence/certificate
```

not the reverse.

**[TCB-CHANGE-003]** Moving logic from the proof kernel into correspondence code is not automatically a TCB reduction; if the correspondence code remains unchecked and can create unsound source claims, trust has only moved.

**[TCB-CHANGE-004]** Adding an independently checked certificate format MAY reduce trust only after the checker validates every semantic fact formerly trusted.

**[TCB-CHANGE-005]** A new `trusted` source form is a language-semantic change and requires corresponding `SPEC.md` authority; TRUST.md alone MUST NOT create one.

**[TCB-CHANGE-006]** A new proof-relevant feature MUST document which existing trust layers it uses and any new trust obligations it introduces before it may be reported as fully conforming.

---

# 40. Verification of the TCB

The TCB SHOULD receive stronger assurance than ordinary compiler convenience code.

Recommended assurance techniques include:

```text
small interfaces
negative/adversarial unit tests
property tests
fuzzing
mutation testing
differential testing against independent semantics
sanitizers
reproducible builds
code review requiring trust-impact analysis
formal specification
mechanized meta-theory
formal verification of critical checkers/lowering
independent implementations for cross-checking
```

These techniques improve confidence but do not alter the trust classification unless they establish an independently checked boundary.

## 40.1 Kernel testing

**[TCB-TEST-001]** The logical checker MUST have negative tests for malformed evidence, wrong types, wrong binders, forged hypotheses, substitution capture, invalid certificates and every primitive inference rule.

## 40.2 Correspondence testing

**[TCB-TEST-002]** Each correspondence rule MUST have positive and negative source-level tests demonstrating both the intended accepted case and the nearest unsound case that must be rejected.

**[TCB-TEST-003]** Cross-feature tests MUST cover interactions capable of invalidating facts, especially aliasing, calls, loops, exceptions, templates, virtual dispatch, concurrency, refinements and memory capabilities.

## 40.3 Erasure/runtime testing

**[TCB-TEST-004]** Erasure/lowering MUST have tests that compare runtime representation/behavior where `SPEC.md` promises preservation.

**[TCB-TEST-005]** ABI-sensitive features MUST have ABI/codegen conformance tests across supported toolchain modes as defined by `COMPATIBILITY.md`.

## 40.4 Trust-report testing

**[TCB-TEST-006]** Trust reporting MUST have tests proving that transitive assumptions are neither lost nor incorrectly added, including cross-TU/imported evidence.

---

# 41. Formal verification and mechanized meta-theory

Mechanized meta-theory can reduce informal trust in the formal core, but only to the extent of the mechanized statement and the trusted theorem-prover/checker chain used to establish it.

Potential properties include:

```text
consistency relative to stated assumptions
substitution
preservation/progress for proof terms
normalization of proof-relevant fragments
soundness of arithmetic certificate checking
soundness of induction/termination rules
erasure preservation
refinement validity preservation
memory capability calculus soundness
```

**[TCB-META-001]** Mechanized proofs MUST identify the formal model/version to which they apply.

**[TCB-META-002]** A mechanized theorem about an abstract compiler pass does not remove trust from the production implementation unless a verified correspondence connects the implementation to that model.

**[TCB-META-003]** External proof assistants/toolchains used to certify meta-theory have their own trust bases; those dependencies SHOULD be documented when claims rely on them.

What is mechanized, and what it does not remove from the TCB, is stated here and in `KERNEL.md` 17.

**Derived definitions (RFC 0040).** The obligation generator relies on
`kernel/derived/family.cpp` to preserve the resolved index order, carrier
and predicate under substitution. This is correspondence TCB. The
formation check validates a closed identity implication and discards
its acceptance. It creates no claim, premise or evidence entry.
Membership, domain and equality obligations still require independent
evidence. The structural recursion builder supplies ordinary definitions
to `Context::define`. Its correspondence to the requested recurrence
matters to a client using that recurrence. The logical checker trusts
neither builder for acceptance. No axiom, new primitive, trust source,
runtime behavior or evidence tag is added. `OrderedModel.v` exhibits a
model of every ordered admission in the formal calculus. The proof
does not establish native implementation correspondence (TCB-META-002).

**Optional evidence replay (TCB-META-002, TCB-META-003).** The native compiler
and `cppl-recheck` continue to rely on the C++ kernel. They never consume
replay results. A separate replay claim relies on the canonical evidence
format (TCB-RECHECK-002), the C++ translation to wire constructors, OCaml
decoding and reporting, Coq and its extraction mappings, OCaml, Zarith and
the host toolchain. Use a trusted build directory. A stale or substituted
checker or compiled Coq module invalidates that claim.

`EvidenceReplay.v` admits definitions in order and checks the goal closed
over its listed premises. The soundness theorems retain the model's conditions
on projections, indexed elements and defined calls. `ReplayLimits.v` checks
intermediate certificate arithmetic in native order, bounds the certificate
at 16,384 nodes and depth 512, and `EvidenceReplay.v` bounds each linear step
at 256 facts. Acceptance still implies the unbounded certificate check.
The executable also refuses out-of-range `@Z` literals and polynomial
coefficients at the extracted range and residue operations. These OCaml guards
can interrupt evaluation and otherwise return the standard extracted
operation's result. The separate `ReplayAudit.v` audits the replay theorems.
It does not certify the guards, extraction, transport or correspondence to
the native implementation. Remaining normalization and translation limits and
term ordering can differ. Investigate every disagreement.

The reported premises and assumptions retain the distinctions of
TCB-RECHECK-003. Replay adds no axiom and changes no native verdict.
For a compilation snapshot, `CompilationReplay` checks each recorded Law
against a unique ordinary Law obligation in the receiving unit. A local
proof or refusal blocks that import. The source must match the recorded
strategy and the proof must match the accepted evidence. Each premise
must match a local trusted declaration and the reported premise list.
The source string does not authenticate a file. Replay checks the evidence
against the receiving claim and preserves its assumptions.
For large contexts and proofs the M5 observer can use its bounded private
typed transport directly. The context is encoded once per verification
and included in each such group. The input ledger still records every
claim, in order, and the extracted checker still checks each candidate.
This changes neither M6 publication nor the proof cache.

On Linux the extracted replay executable prepares its process stack
before reading the private wire. Direct calls and calls via `replay.sh`
use the same 1 GiB stack budget, bounded by the inherited hard limit.
A hard limit below 64 MiB or failure to prepare the stack produces an
execution error before any verdict. The process helper receives no
evidence or proof results. Stack space alone does not ensure completion.

Whole-suite observation compares native and extracted results. It accounts
for every obligation reaching `automation::verify`. Direct written proofs,
scoped premises, automatic induction, imported Laws, logical resource checks
and standalone composition are recorded at the check itself, including
refusals. Composed contracts within a verification share that call's immutable
context. For an imported Law, admission checks the implication from
the local premises. Verification records the claim and its premises separately.
Absence of a candidate supplies no mathematical judgment. Speculative search
is not an additional published claim. A private wire observation of a claim
outside the canonical format's limits is not an M6 artifact.

The extracted public replay uses `ReplayExecution.v`: only a successful
normal return from the shared bounded execution model can report a proof.
Its success refines the existing logical checking judgment; a modeled refusal
is not a proof of the corresponding native C++ refusal. The model's allocation
policy and limits do not establish C++ execution or memory safety. The coverage
and exit criteria remain in `STATUS.md`.

**Build-plan replay (TCB-RECHECK-004).** `tools/formal/replay-build.sh`
provides a separate practical integrity boundary for a captured build.
The caller supplies the complete ordered unit plan and retains the returned
manifest digest independently. Unit names are opaque identifiers. Names
such as `1`, `01` and `1e0` bind distinct entries even when a numeric
conversion would make them equal. Capture uses the native compiler, its existing
verification interfaces and canonical proof evidence, and requires the
extracted checker to accept each listed proof. Verify mode checks the anchored
manifest and current artifact bytes, source and dependency digests from the
interfaces, executable identities and independent replay verdicts. The
manifest records hashes of the compiler, emitter, proof checker and erasure
checker executables. Dynamic libraries, the host environment and the complete
toolchain remain outside that inventory.
It assumes trusted tools and plan, a stable build environment and a trustworthy
capture and receipt. Hashes detect changes relative to that receipt; an
attacker controlling both the receipt and bundle can replace both. No signature
or attestation is implied. Explicit `TRUSTED` and `RELATIVE` statuses retain
their meaning, including in a successful build report.

Manifest v5 binds the pre-projection `evidence.source` and the per-unit
`evidence.erasure` observation. The first records contextual syntax before
the projector can choose a mask or generate a replacement. The extracted
`ErasureSource.check_program` requires agreement of the two observations
on the input, directive locations, every annotated region and every
runtime-bearing construct. Its unit check establishes the path, reconstructs
the canonical alias, validator, indexed carrier and empty statement
replacements from source token intervals and compares the complete
projection. A validator stands beside each declaration that a recorded
validation resolves to and beside no other (RUNTIMECHECK-018).
Plain units supply the preprocessed text for both sides. For C++L units the
recorder reads the selected runtime file back and compares its digest with
the compiler's.
Rocq checks the outer syntax and boundaries of proposed proof spans,
including the pairing of an inline proof with a Law. It checks the source
spelling of a split and the gaps between recorded lowering tokens. It
refuses a proof span whose first word `::` follows (WORD-014).

A unit that writes mathematical declarations is observed as it was
written. The source observation records the preprocessed unit before math
mode and, for each declaration math mode replaced, its bytes and the
fragment put in their place. The checker makes each replacement itself.
Every replaced region must be one whole declaration of GRAMMAR 3.1 at a
word boundary with no directive line. Every byte of a fragment that is not
a space must lie in a proof span of the checked plan, no proof span may
cross the fragment's boundary and no inline body may follow it.
`ErasureSource.written_unit_erasure` states the result: outside the
replaced declarations the checked program is the written unit, line for
line, and the certified runtime unit is that program with every
specification construct erased, the fragments among them. Which
declarations math mode selects, and that they stand outside literals and
comments, remains an observation of the frontend (TCB-SOURCE-002).

The source of contextual roles is still the frontend (TCB-SOURCE-002).
Both observations use its lexer and recognizer. An incorrect classification
shared by both, such as treating an ordinary name as a ghost, remains a
source correspondence error. The completeness check is relative to the
recorded source syntax. It catches an omission or addition by the eraser.
Trusted boundaries include faithful recording, preprocessing, ghost
admissibility, template instantiation and lookup, directive and token
provenance, the binding to Clang's actual input and native compilation.
The proof uses the same ordinary C++ semantics on both sides. It does
not verify Clang, prove absence of undefined behavior or validate the
analysis AST for arbitrary C++.

The replay boundary includes the new source recorder, the extracted
checker transport and the wrapper's exact result check. There is no new
kernel rule, axiom or trusted Law. Neither `ERASURE-CERTIFIED` nor the
standalone byte check's `ERASURE-MATCH` can discharge a claim or promote
a runtime validation to a proof.

The optional `--certify-erasure` result additionally relies on the driver's
selection of declarations by physical offset, the separate Clang parse of
the checked runtime buffer, and faithful serialization of both ASTs.
The checker compares the target, exported ABI, scalar bodies and calls
against the certified unit. Its theorem concerns the two recorded scalar
executions. It cannot establish that the captures came from those bytes,
or that native code implements Clang's semantics. The ordinary build
protocol requires `ERASURE-CERTIFIED` independently of scalar capture.
The additional parse grants no authority to accept evidence or change a
verification status.

TCB-RECHECK-004 still applies. Plan completeness and generation of every
required source obligation are assumptions. The erasure theorem in
[KERNEL.md](KERNEL.md) covers the classified input for any fixed C++
observation relation. Source correspondence, the native implementation
of that relation, ABI implementation and resource safety remain separate
obligations.

- **Model and version (TCB-META-001).** `formal/rocq` states the core `cppl-core-0.19.0`. `tests/architecture/formal_model.sh` fails if the kernel's core version, or its number of term formers, integer primitives, float primitives, float lemma rows, integer lemma rows or evidence formers, differs from the model's.
- **Proof assistant (TCB-META-003).** Rocq 9.3.0 with Stdlib 9.2.0 is the configured toolchain (see `CI.md`). Every audited theorem must be reported by `Print Assumptions` as closed under the global context: it rests on the prover's kernel and on no axiom, and no proof in the model is admitted (`tools/formal/check.sh` fails otherwise). Historical Coq 8.18.0 results are not evidence of a successful Rocq audit.
- **What is proven.** `check_sound`: evidence the model's checker accepts, well formed or not, establishes a proposition true in every interpretation and environment, provided normalization preserves the meaning of typed terms and an accepted arithmetic step's facts entail its goal. `nf_sound` discharges the first provision for the model of the kernel's normalization in `Normalize.v` (definition unfolding, the ring normal form modulo `2^w`, and every fold), and `check_sound_normalized` is `check_sound` with reflexivity deciding equality by it. `syntactic_consistency` and `syntactic_soundness` discharge both provisions for the checker whose reflexivity compares terms as written and which has no arithmetic step: the rules other than 1 and 9 cannot establish `False`, unconditionally. Existential introduction and elimination are among the rules these theorems cover. `check_certificate_sound`: an accepted linear-arithmetic certificate leaves its system with no integer solution. `lin_sound_model` discharges the second provision for the model of the kernel's arithmetic translation in `Linear.v`: a valuation that makes the facts true and the goal false is an integer solution of the system the translation builds, so with `check_certificate_sound` an accepted step's facts entail its goal. `check_sound_closed` is `check_sound` with reflexivity deciding by the modeled normalization and linear arithmetic by the modeled translation and certificate checker, and `check_consistent_closed` that no evidence establishes `False` in that checker. Neither has a premise about either procedure. `kernel_sound` and `kernel_consistent` restate them over every admitted context and every model of it, with the checker's acceptance as the only premise (V1 gate G13). Their remaining premises are that the interpretation gives every observation, element and call a value of its type and every admitted definition the meaning of its body, and that every definition has a supported result type and a body of that type (`KERNEL.md` 17).
- **What stays trusted (TCB-META-002).** The C++ kernel remains the logical TCB. The correspondence between `formal/rocq/Checker.v` and `kernel/src/check.cpp` is a rule-by-rule transcription checked by review and by the drift test, not a verified refinement. Normalization (TCB-CORE-004) and the translation of arithmetic facts into constraints are proven for their models, and `kernel/src/context.cpp`, `kernel/src/arithmetic.cpp` and `kernel/include/cppl/kernel/linear_builder.hpp` with `kernel/src/linear.cpp` correspond to those models by transcription, as the checker does; the model's term order differs from the kernel's in placement only, and where it does, the translation can share variables differently. The model has no resource limits, its recursion bounded by fuel alone, and its arithmetic is unbounded where the kernel's is 128-bit and refuses on overflow; both only make the model accept more. The model and the kernel are checked against one table of 197 normalizations at the edges of every primitive (`KERNEL.md` 17); that is evidence for the transcription on those terms, not a proof of it, a table of 97 arithmetic steps, every path of the translation, is checked the same way for the constraint systems the two build, and a table of 179 verdicts, an acceptance and its near misses for every rule and for the compositions of proof `let`, a split of `cases`, `contradiction`, `apply`, proof instantiation, equality conversion, symmetry, definitional evidence and automation's case analysis, for what the two checkers accept. For the checker, the normalization and the translation, the independent finite model and the fuzz targets (`KERNEL.md` 16) remain the evidence about the C++. The optional replay path below leaves this boundary in place.
- **Derived rules of proof statements and automation (TCB-META-002).** `formal/rocq/Derived.v` states the compositions of kernel rules that `compiler/obligations/src/generate_proofs.cpp`, `generate_cases.cpp` and `generate_evidence.cpp` elaborate proof statements to, and proves of the model's checker that each is accepted exactly when its parts are and is sound as a rule. Proof `let` (RFC 0024) is an implication introduction over the rest of the body eliminated at the evidence for its proposition: it is accepted exactly when the evidence proves the proposition without naming `h` and the rest proves the goal with the proposition supposed, at the top and underneath the goal's quantifiers (`chk_let`, `chk_quantify`, `chk_let_quantified`, `check_let`, `kernel_let`), and what it is accepted for holds (`let_sound`, `kernel_let_sound`). `assume` adds exactly the premise the goal supposes, and `rewrite` checks the rest against the motive at the equality's right side (`chk_assume`, `chk_rewrite`). A split of `cases` is conditional elimination at a boolean discriminator, accepted exactly when each case proves the goal with the discriminator's truth or falsity supposed (`chk_split`, `split_sound`). A contradiction, and an omitted case, is falsity elimination from a linear-arithmetic refutation whose verdict does not depend on the goal, and what it is accepted for is that the context cannot occur (`chk_contradiction`, `contradiction_goal_free`, `contradiction_sound`). Induction with written arms is accepted exactly when the zero arm proves the base and the successor arm proves the successor's case with the range premise and the hypothesis supposed (`chk_induction`, `induction_sound`). `apply` is accepted exactly when the chain it eliminates is well formed, its evidence proves the chain and each premise's evidence proves that premise (`chk_apply`), and a proof instantiated at arguments exactly when the quantified proposition is well formed, its evidence proves it and each argument has the type its quantifier binds, where every definition has a supported result type (`chk_instantiate`). Evidence for one equality offered for another whose sides have the same normal forms is accepted exactly when the evidence is (`chk_convert`, `convert_sound`). Automation's compositions are stated the same way: symmetry (`chk_symmetry`), a total contract's theorem linked to its body at reflexivity (`chk_linkage`), definitional evidence, accepted in any context exactly when every equality it reaches is definitional (`chk_definitional`), case analysis on a boolean (`chk_cases_on`), a rewrite through the motive automation builds, which the goal is the instance of at the side rewritten (`rewrite_context_inst`, `chk_rewrite_context`, `chk_rewrite_context_back`), and a split on a selection inside a premise, conditional elimination under the motive `stated -> goal` and then implication elimination at the premise (`chk_premise_split`). A case analysis on a comparison a premise or a goal states as a value (`boolean_case_split` in `compiler/automation/src/boolean_cases.cpp`) is built from these alone: case analysis on the comparison, a premise restated at the value a premise in scope gives the comparison, by symmetry, a rewrite through the motive abstracting the comparison and implication elimination at the restated premise, and a goal restated at that value, proven and carried back by one rewrite through the motive abstracting the comparison in the goal; it has no statement of its own in `Derived.v`. A proof's closure over the trusted laws it rests on is accepted exactly when its evidence proves the claim with them supposed (`chk_relative`); where a relative proof is used, each of its laws discharged at the hypothesis supposing it is accepted exactly when the proof is and each hypothesis states its law (`chk_discharge`); and an omitted case, its refutation closed over the path's introductions and then the trusted laws, exactly when the refutation is, whatever the goal (`chk_intros`, `chk_omitted_case`, `omitted_case_goal_free`). These add no trust and remove none: the kernel checks the composition rule by rule whatever the theorems say. They do not establish that the generator builds those compositions, which rests on reading; `kernel_derived_rules_test` checks the same equations of the C++ kernel over generated derivations, `unit_automation_compositions_test` puts goals to the producers that build automation's compositions, and the generator stays in the correspondence TCB.
- **Correspondence lemmas for the mathematical integers (TCB-META-002).** `formal/rocq/Domains.v` states `@N` and the conversions between the machine integers and `@Z` as `compiler/obligations` lowers them, and proves what each statement means. The membership of `@N`, `0 <= n` at `@Z`, means that, and a quantifier over `@N` ranges over the naturals (`nat_member_sound`, `nat_quantifiers`). `+`, `*`, `/` and `%` of naturals are natural (`nat_closed`). The obligation of `a - b` at `@N` and that of `@N(x)` hold exactly where the result is natural (`nat_sub_defined`, `nat_of_defined`). `@Z(x)` of a machine integer is its value and converts back to it (`z_embedding`). A value of `@Z` survives a conversion into a machine type exactly within the type's range (`z_narrow`). The checker refuses unguarded integer induction (`z_no_induction`). They do not establish that `membership` in `contracts_membership.cpp` and `Definedness::Natural` in `definedness.cpp` build those statements: that rests on reading and on the tests, and the generator stays in the correspondence TCB.
- **Correspondence lemmas for bit operations (TCB-META-002).** `formal/rocq/Bits.v` proves, over the integers and the model's `wrap`, the identities `compiler/obligations/src/bits.cpp` states C++ shifts and bitwise operators by. `<<` is `MulWrap` by the literal `wrap(2^k)` (`shl_lowered`), exactly the shift where the overflow obligation holds (`shl_exact`). `>>` of a nonnegative value is `Quotient` by that literal (`shr_lowered`). `x & m` for a constant mask is the sum, over the mask's runs, of `x mod 2^hi - x mod 2^lo` (`masked_lowered`, `masked_empty`). `x & y` is the sum of `2^i` times the product of the two bits `i` (`conjoined_lowered`). `x | y` and `x ^ y` are `x + y - (x & y)` and `x + y - 2(x & y)` (`or_lowered`, `xor_lowered`). `x ^ ~0` is the greatest value less `x` (`xor_ones_lowered`). A signed operand reinterpreted as `w` bits and read back gives the C++ value (`signed_and`, `signed_or`, `signed_xor`, `signed_conjoined`). These establish that the formulas are exact, whatever the nesting of their sums. At an unknown count, the balanced `Select` tree on `Less` that `by_count` builds selects the arm of the count's own value for every count of its type below the width (`select_count_clamp`, `by_count_sound`), so the shift and its overflow obligation are proven at a variable count too (`shl_by_count`, `shl_by_count_exact`, `shr_by_count`). They do not establish that `bits.cpp` builds those formulas: it is tied to them by reading and by its tests only. Nothing the kernel checks rests on them, and the generator stays in the correspondence TCB.
- **Floating point (TCB-META-002).** `formal/rocq/FloatRound.v` and `FloatOps.v` state IEEE 754 binary32 and binary64 (`FOUNDATIONS.md` §110) over Coq's integers, with no external library: rounding to nearest with ties to even is proven correct and unique (`round_pos_correct`, `round_pos_unique`), overflow exactly at its threshold (`round_pos_none`), and each operation's evaluation the one value its rounding relation allows (`fadd_correct`, `fmul_correct`, `fdiv_correct`, `of_int_correct`, `fconvert_correct`). `FloatEncode.v` proves the literal encoding one to one on canonical encodings (`encode_decode`, `decode_encode`, `encode_canonical`). `FloatCell.v` and `FloatKernel.v` prove the kernel's integer evaluation of each primitive equal to the encoding of the model's value on the decoded operands (`kadd_correct` to `ktrunc_correct`), with every intermediate integer below `2^(2p + 3)`, `2^109` for binary64 (`kadd_width`, `kmul_width`, `kdiv_width`, `norm_width`). In the core, `nfprim_sound` proves that a fold and the operand order of `fadd` and `fmul` keep a term's type and value, so `nf_sound` and `check_sound` cover the float sort. `FloatOrder.v` proves the classification, order, negation and monotonicity facts rows 23 to 50 transcribe (`finite_between`, `fle_trans`, `fneg_antitone`, `fadd_monotone_r` to `fdiv_monotone_r_neg`, `of_int_finite`), the monotonicity facts over finite operands only, and `float_row_sound` proves every row of `float_fact` in every interpretation. `tools/formal/check.sh` states each row of `tests/kernel/float_edges.tsv` as an `Example` that the model's operation and the kernel's evaluation give the row's result and that the model's normalizer folds the row's term to it. What stays trusted: `kernel/src/floating.cpp` and `kernel/src/float_facts.cpp` correspond to `FloatKernel.v` and `FloatFacts.v` by transcription, as the rest of the kernel does, with the edge table and the comparison against the host's hardware as the evidence about the C++. That the model is IEEE 754 rests on reading it against the standard, and on the vectors and hardware comparisons that agree with it, since a model cannot be proven against prose. That the runtime's `float` and `double` are that model rests on the target items TCB-ARITH-007 to TCB-ARITH-009.
- **Integer lemma table (TCB-META-002).** `formal/rocq/IntFacts.v` states rule 19's twelve rows and proves each throughout its stated domain over Coq's integers, with no external library: the quotient by a divisor other than zero stays in range unless it is the least value over -1 (`quot_in_range`), its product with the divisor lies between zero and the dividend (`quot_mul_between`, `mul_quot_in_range`), and it moves toward zero as a positive divisor grows (`quot_antitone_nonneg`, `quot_antitone_nonpos`). `quot_rem_wrap` establishes reconstruction, including the zero divisor in the total core. `rem_self_value` and `quot_self_value` state a value divided by itself: the remainder is 0 at every value, and the quotient 1 at every value but 0 in every type that has a 1 (`one_in_range`). `int_row_sound` proves every row true in every interpretation, `Checker.v`'s `chk_sound` covers rule 19 with it, and `Audit.v` requires each closed under the global context. The C++ transcription stays trusted.
- **Models of the surrounding layers (TCB-META-002).** `MachineDefined.v`, `RefinementCore.v`, `TerminationCore.v`, `ErasureCore.v`, `TrustClosure.v`, `Core*.v`, `Resource*.v` and `ReplayInventory.v` prove principles of machine definedness, refinement, descent, erasure, trust propagation, resource permissions and claim inventories about the models they define (`KERNEL.md` 17). No part of the correspondence, erasure, resource or reporting TCB leaves the trust base through them, since nothing connects the C++ code to these models.
- **Scalar unit certification (TCB-META-002, TCB-META-003).** The `Compilation*.v` modules validate the recorded observation of one compilation unit as data and prove that the claims of an accepted unit hold in the model's semantics of the admitted scalar fragment. The observation is produced by the compiler itself and is trusted to describe the unit that was compiled: what Clang resolved, and the VIR the compiler lowered from it. A certified unit is therefore a statement about the admitted model fragment. It is not evidence that the native compiler implements that semantics, that erasure preserves it or that the machine code does, and native execution refinement stays the open obligation of M7 (5.5). `tools/formal/REFINEMENT.md` describes how to run it.

---

# 42. Relationship between proof trust and runtime trust

C++L deliberately distinguishes these questions:

```text
1. Is the formal proposition established?
2. Is that proposition the correct formalization of the C++L source?
3. Does the compiled executable preserve the verified source behavior?
```

A `PROVEN` formal proposition can be mathematically correct while an executable-level claim is invalid because correspondence, erasure or native compilation is wrong.

Conversely, a program may execute correctly even when no formal proof exists.

**[TCB-SEPARATION-001]** Tooling and documentation MUST NOT conflate these three assurance questions.

**[TCB-SEPARATION-002]** Reports SHOULD allow users to distinguish at least proof validity, source correspondence and runtime preservation dependencies.

---

# 43. Conformance requirements

A complete conforming C++L implementation MUST satisfy all applicable requirements of this document.

In particular it MUST:

1. identify the logical, correspondence, runtime, artifact/reuse and reporting trust layers;
2. reject invalid formal evidence;
3. preserve explicit trusted-assumption provenance transitively;
4. prevent hidden assumptions from entering accepted proof;
5. prevent unsupported semantics from being promoted to proof or trust automatically;
6. ensure source-to-core correspondence for every accepted verified construct;
7. generate every proof obligation required by `SPEC.md`;
8. model control flow without leaking path facts;
9. model calls, effects, aliases, places and logical versions conservatively;
10. check memory capabilities and bounds according to `SPEC.md`;
11. enforce recursive refinement validity across construction, mutation and boundaries;
12. model C++ arithmetic and undefined-behavior preconditions without mathematical substitution that changes semantics;
13. treat representation/decomposition models as correspondence-TCB responsibilities;
14. preserve termination/partial-correctness distinctions;
15. preserve class, constructor, destructor, virtual, template, exception and concurrency trust obligations;
16. preserve foreign/library/environment trust dependencies;
17. erase/lower C++L constructs without changing required runtime semantics;
18. preserve promised ABI behavior;
19. bind cross-TU/module verification metadata to exact semantic entities;
20. reuse caches/artifacts only with sufficient semantic dependency validation;
21. report assurance statuses and trusted closures accurately;
22. treat trust expansion as an explicit reviewed change; and
23. fail closed whenever required trust-critical information cannot be established.

A toolchain that omits a language feature MAY be incomplete, but it MUST NOT claim conformance for that feature by accepting a weaker trust interpretation.

---

# 44. Non-goals of this document

This document does not specify:

```text
concrete parser architecture
VIR class layouts
source file paths
solver search algorithms
cache database schema
CLI command names
IDE UX
release schedule
implementation maturity
current test counts
current kernel version numbers
current unsupported features
roadmap ordering
```

Those belong to implementation/status/tooling documents.

This document also does not require zero trust. Native execution necessarily depends on some implementation and environment unless the entire stack is independently verified.

The objective is **explicit, minimal, auditable, reducible trust**.

---

# 45. Fundamental trust rule

For every claim reported as `PROVEN`, C++L MUST be able to account for:

```text
what proposition was established
what source/runtime semantics that proposition represents
what evidence established it
what checker accepted the evidence
what explicit trusted assumptions it depends on
what correspondence components must be correct
what runtime components must be correct for executable-level meaning
what imported artifacts/models it depends on
```

The acceptable answer is never merely:

```text
because the compiler said so
```

The governing principle is:

> **Proof authority should be small; correspondence trust should be explicit; runtime trust should be separated; assumptions should be visible; and every uncheckable gap should fail closed rather than silently become truth.**

---

# Annex A (normative) — Trust classification matrix

This annex is normative.

The table classifies common components by default. A concrete implementation MAY reduce trust through independent checking, but MUST document the checker and the exact property it validates.

| Component / responsibility                           |                             Logical TCB |                 Correspondence TCB |                    Runtime TCB |            Artifact/reporting TCB | Notes                                            |
| ---------------------------------------------------- | --------------------------------------: | ---------------------------------: | -----------------------------: | --------------------------------: | ------------------------------------------------ |
| core proof checker                                   |                                     yes |                                 no |                             no |                                no | validates formal evidence                        |
| definitional equality / normalization used by kernel |                                     yes |                                 no |                             no |                                no | acceptance-critical                              |
| kernel type/binder/substitution checker              |                                     yes |                                 no |                             no |                                no | acceptance-critical                              |
| independently checked proof search                   |                                      no |                                 no |                             no |                                no | producer only                                    |
| solver with checked certificate                      |                                      no |           translation may be corr. |                             no |                                no | certificate checker may be logical TCB           |
| directly trusted solver                              |                           yes/auxiliary |                        translation |                             no |                            report | must be disclosed                                |
| C++L recognizer/parser                               | only if proof checking depends directly |                                yes |           possibly via erasure |                                no | source interpretation                            |
| Clang semantic analysis                              |                                      no |                                yes |                            yes |                                no | ordinary C++ authority                           |
| VIR construction                                     |                                      no |                                yes |                             no |  imported VIR may be artifact TCB | source correspondence                            |
| obligation generation                                |                                      no |                                yes |                             no |                                no | omitted obligations are unsound                  |
| path/CFG lowering                                    |                                      no |                                yes |                             no |                                no | path facts                                       |
| call-summary binding                                 |                                      no |                                yes |                             no |                metadata transport | exact entity required                            |
| Place/PlaceVersion mapping                           |                                      no |                                yes |                             no |                                no | storage identity/versioning                      |
| alias/effect analysis                                |                                      no |                                yes |                             no |                                no | must be conservative                             |
| memory capability checker                            |       if implemented as core logic, yes |                      otherwise yes |                             no |                                no | invalid capability can make source claim unsound |
| refinement-crossing generator                        |                                      no |                                yes |                             no |                                no | complete `Valid` obligations                     |
| representation/decomposition provider                |                                      no |                                yes |                             no |                                no | wrong partition can be unsound                   |
| loop VC generator                                    |                                      no |                                yes |                             no |                                no | if loop rule not kernel-native                   |
| termination checker outside kernel                   |                                 depends |                                yes |                             no |                                no | checker must be trusted/independently checked    |
| standard-library semantic model                      |                                      no |                                yes | yes for runtime correspondence |                  version metadata | public semantics mapping                         |
| FFI contract                                         |                                      no |                   assumption/corr. |                            yes |                            report | explicit trust unless verified                   |
| `trusted law` proposition                            |                         not a component |                explicit assumption |         maybe external runtime |                            report | remains in trust closure                         |
| `unsafe` marker                                      |                                      no |                    effect boundary |          runtime code executes |                            report | supplies no facts                                |
| erasure/lowering                                     |                                      no |              source/runtime bridge |                            yes |                                no | correctness-critical                             |
| native C++ compiler optimizer/codegen                |                                      no | may affect source semantic answers |                            yes |                                no | executable-level guarantee                       |
| linker/LTO                                           |                                      no |                                 no |                            yes |                                no | symbol/ABI behavior                              |
| proof cache storing evidence then rechecking         |                                      no |                                 no |                             no | usually no trust beyond integrity | corruption causes rejection/miss                 |
| verdict-only proof cache                             |                                      no |                                 no |                             no |                               yes | reuse logic is trusted                           |
| cross-TU verification metadata                       |                                      no |                                yes |                             no |                               yes | binding/invalidation critical                    |
| diagnostics text                                     |                                      no |                                 no |                             no |                        usually no | unless used as machine authority                 |
| assurance status/report generator                    |                                      no |                                 no |                             no |                               yes | must not overstate assurance                     |
| AI assistant                                         |                                      no |                                 no |                             no |                                no | candidate producer only                          |

---

# Annex B (normative) — Correspondence obligations by feature

This annex is normative. It summarizes the minimum trust-sensitive correspondence that an implementation must preserve for each language family. It does not replace the detailed semantics in `SPEC.md`.

## B.1 Laws and proofs

The implementation must correctly preserve:

```text
Law declaration identity
parameter quantification
expects premise
proves conclusion
proof-body goal
trusted vs proved declaration status
proof reference instantiation
binder scope
trust closure
```

It must never turn declaration presence into proof evidence.

## B.2 Function contracts

The implementation must correctly preserve:

```text
callable identity
entry values
normal-return state
result binding
old(...) entry snapshots
reference/pointer post-state
callee precondition obligations
postcondition availability only after successful verified normal return
effect summary application
```

## B.3 Refinements

The implementation must correctly preserve:

```text
refinement declaration identity
base type
index parameters
predicate
recursive Valid(T,v)
logical version on which validity is known
all construction/write/call/return crossings
erasure identity
```

## B.4 Storage and memory

The implementation must correctly preserve:

```text
place identity
projection path
region/lifetime
logical version
may-alias relation
read/write capability
initialization
provenance
extent/bounds
effect invalidation
```

A false negative may reject valid code. A false positive that grants access or preserves stale facts can be unsound.

## B.5 Control flow

The implementation must correctly preserve:

```text
evaluation order
condition polarity
short-circuit behavior
branch reachability
join facts
returns
break/continue
loop iteration edges
exceptional exits
```

## B.6 Arithmetic and conversions

The implementation must correctly preserve:

```text
resolved operator
operand/result types
promotions/conversions
width/signedness
overflow/definedness conditions
comparison semantics
cast category
floating-point format and evaluation method
floating-point literal value as the compiler's encoding
floating-point environment assumption
```

## B.7 Cases/decomposition

The implementation must correctly preserve:

```text
representation identity
complete state partition
residual states
payload/component identity
arm binder scope
impossible-state proof
```

## B.8 Induction and termination

The implementation must correctly preserve:

```text
induction domain
base/successor/structural cases
predecessor relation
induction-hypothesis proposition
well-founded measure
recursive/continuing edges
decrease comparison
```

## B.9 Classes and virtual dispatch

The implementation must correctly preserve:

```text
this/object identity
base/member construction order
lifetime
refined subobject validity
override relation
base/derived contract substitutability
dynamic target set
virtual effect guarantees
```

## B.10 Templates

The implementation must correctly preserve:

```text
template declaration identity
concrete substitution
instantiation-specific contracts/refinements
NTTP values
specialization selection
verification metadata visibility
```

## B.11 Exceptions

The implementation must correctly preserve:

```text
normal vs exceptional exits
unwinding/destruction effects
exception specifications
postconditions that do/do not apply
```

## B.12 Concurrency

The implementation must correctly preserve:

```text
thread interference
atomic operations
memory order
synchronization/happens-before
ownership transfer
facts invalidated by interference
```

## B.13 Erasure

The implementation must correctly preserve:

```text
which source is proof-only
which source remains runtime-bearing
canonical refinement lowering
runtime validation
runtime side effects
ABI/calling convention
object lifetime/destruction
```

---

# Annex C (normative) — Trust report semantic schema

This annex is normative for the semantic information exposed by machine-readable trust reporting. It does not mandate a concrete file format.

## C.1 Build record

A build-level record must be able to represent:

```text
build identity
C++L compiler identity
formal calculus identity
proof checker identity
selected C++ mode
target/ABI identity
runtime compiler/linker identity when executable assurance is claimed
verification configuration
set of reportable claims
set of trusted assumptions
set of unsafe/unverified/runtime-checked boundaries relevant to selected claims
external/library/environment assumption classes
imported artifact identities
```

## C.2 Claim record

Each reportable claim must be able to represent:

```text
claim semantic identity
source entity/location provenance
status
proposition/evidence identity
trusted-assumption closure
proof dependencies
runtime-check dependencies
unsafe dependencies
unverified dependencies
external model dependencies
cross-TU/imported metadata dependencies
checker/calculus version
```

## C.3 Trusted-assumption record

Each trusted assumption must be enumerable with:

```text
semantic identity
declaration/import provenance
proposition identity
premise/parameters
source package/module if imported
dependents or reverse-dependency discoverability
```

## C.4 Directly trusted automation

If any solver, plugin, external checker or generated summary is trusted without independently checkable evidence, the report must identify:

```text
component identity/version
scope of claims affected
reason direct trust is required
configuration affecting semantics
```

## C.5 Status integrity

A report consumer must be able to determine whether a `PROVEN` claim has a non-empty trusted closure without parsing human prose.

---

# Annex D (normative) — TCB change review checklist

Every change affecting verification semantics or assurance reporting MUST be evaluated against this checklist.

## D.1 Logical core

- Does the change add a proof rule?
- Does it change definitional equality or normalization?
- Does it change term typing, substitution or binders?
- Does it trust a new decision procedure directly?
- Does it change certificate checking?
- Does it introduce an axiom or primitive assumption?

If yes, the logical TCB and calculus/version compatibility must be reviewed.

## D.2 Correspondence

- Does the change recognize new source syntax?
- Does it map a new C++ construct into formal terms?
- Does it create new obligations?
- Can it omit an obligation?
- Does it alter CFG/path conditions?
- Does it alter place/alias/effect semantics?
- Does it alter representation decomposition?
- Does it alter refinement validity/crossings?
- Does it alter template/virtual/exception/concurrency reasoning?

If yes, correspondence-TCB obligations and adversarial tests must be updated.

## D.3 Runtime

- Does it change erasure/lowering?
- Does it change emitted C++?
- Does it change ABI or calling convention?
- Does it remove or alter runtime validation?
- Does it change linked libraries/toolchain assumptions?

If yes, runtime-TCB analysis and preservation tests must be updated.

## D.4 Reuse/artifacts

- Does it change proof or metadata serialization?
- Does it change cache keys or dependency invalidation?
- Does it import new metadata across TUs/modules?
- Does it trust a stored verdict instead of rechecking evidence?

If yes, artifact/reuse TCB must be reviewed.

## D.5 Reporting

- Does it introduce a new assurance status?
- Can it hide a trusted/unsafe/unverified dependency?
- Does it change trust-closure propagation?
- Does it change machine-readable report fields?

If yes, reporting TCB and compatibility must be reviewed.

## D.6 Trust expansion decision

A review MUST explicitly record one of:

```text
TCB unchanged
TCB reduced by independent checking
TCB expanded: <new trusted responsibility>
trusted-assumption surface expanded: requires SPEC change
runtime/environment assumption changed
```

Silence is not an acceptable trust-impact assessment for a trust-sensitive change.

---

# Annex E (informative) — Mental model

This annex is informative.

A useful mental model is:

```text
C++L source
    │
    ├── ordinary C++ meaning -----------------------------┐
    │                                                     │
    └── C++L specification meaning                        │
            ↓                                             │
      correspondence TCB                                  │
            ↓                                             │
      formal obligations + storage/capability obligations │
            ↓                                             │
      proof producers (untrusted when independently checked)
            ↓
      logical/capability checkers                         │
            ↓                                             │
      PROVEN under explicit trust closure                 │
            │                                             │
            └── erasure/lowering → C++ compiler → binary ─┘
                          runtime TCB
```

The proof checker answers:

```text
Does this evidence establish this formal goal?
```

The correspondence TCB answers:

```text
Is this the right formal goal for this source program?
```

The runtime TCB answers:

```text
Does the executable preserve the runtime behavior that was verified?
```

The trust graph answers:

```text
Which explicit assumptions remain underneath the claim?
```

A mature assurance story requires all four answers.
