# RFC 0055 — Written proofs of mathematical Laws

## Status and scope

Accepted for C++L 1.2.0. [SPEC §10.7.8](../SPEC.md#1078-written-proofs-of-mathematical-laws),
SCHEMA-070 through SCHEMA-075, states the rules. The proof statements of
[SPEC §15.6](../SPEC.md#156-proof-statement-semantics) keep their meaning.
No syntax is added and nothing under `kernel/` changes.

## Motivation

A mathematical Law (GRAMMAR.md 3.1) with a body accepted one statement, an
`exact` of an earlier Law. A theorem that needs an intermediate term had no
proof. Cancellation in a group multiplies both sides by an inverse that
occurs in neither the premises nor the goal. Automation that selects
instances of quantified premises cannot be expected to invent it. The
author knows the term and has to be able to write it once, in the Law.

## Design

A proof statement works on a sequent: the binders in scope, the premises in
force and the goal. Every statement that establishes a proposition states a
claim over the sequent that stands where it is written, and that claim goes
through the existing pipeline unchanged: typed encoding, reduction by the
shared reader, automation, kernel proof, evidence and independent replay.

The claim of the Law is the declared statement. Its edge is

```text
(cut (assumption) step...)
step ::= (intro) | (lemma position (d<identity>))
```

The reader starts from the declared sequent and applies the steps in order.

* `intro` opens the goal's leading universal binder as the next context
  binder, or moves the goal's antecedent behind the premises.
* `lemma` requires the earlier claim at `position`, with the stated
  identity, to have exactly the context and the premises in force. Its
  conclusion joins the premises.
* `assumption` requires the remaining goal to be one of the premises.

The kernel proposition of the cut is the fixed valid implication of falsity
by itself. The truth of the declared statement rests on the lemma claims,
which are obligations of the same unit with their own kernel proofs. This
is the composition that PROOF-014 asks of a proof binding: evidence for the
bound proposition and evidence for the goal under it are both checked.

The driver maps source statements to steps and claims.

| Statement | Effect |
| --- | --- |
| proof binding with evidence | one claim for the bound proposition, one `lemma` step |
| proof binding with a body | the body's own cut, one `lemma` step |
| `assume` of the goal's antecedent | one `intro` step |
| `assume` of an unnamed premise | the premise gets the name; no step |
| `exact`, `apply` | one claim for the goal, one closing `lemma` step |
| `refl` | one claim for an equality with identical sides |
| end of body | one claim for the goal, left to the automation |

Evidence is a fact in scope, optionally applied to written terms, or an
earlier Law applied under SCHEMA-067. The driver checks that the conclusion
of the evidence is the goal. It does not prove anything: the claim is still
found by the automation and checked by the kernel, and the reader checks
the steps again from the certificate alone.

## Citing Laws that are no typed claims

Only a typed claim could be cited at first. The Laws of `<cppl/math/...>`
are concrete Laws, checked through Clang, and a Law over scalars with the
model operations has a scalar certificate, so a Law with a type parameter
or a named premise could use neither. The driver now reads the statement
of such a Law as a mathematical Law and claims it (SCHEMA-098,
SCHEMA-099). The claim is proven anew, by the written proof of the cited
Law or by the automation, and is an ordinary typed claim of the unit. The
reading decides only what is claimed: a statement read wrongly would be
proven or refused as it was read, and a body could not use it for more.

Two ways were not taken. Handing over the kernel evidence of the cited Law
needs a step in the trusted reader that relates two encodings of one
statement, the elaborated C++ one and that of the certificate. Rendering
the library as typed Laws would give up the C++ notation that its users
read and the check through Clang. The price is that a Law is proven twice
where it is cited, and that a statement whose only known proof is the
ordinary one cannot be cited. Of 645 rendered Laws, every tenth of
`<cppl/math/...>`, each cited at its own parameters, 463 are proven. The
typed automation does not prove 152, most of them over sets, multisets
and slices of sequences; 20 have no typed form, such as `@N(e)` of an
integer or a map of sets; and 10 are stated over C++ types.

A bound that the premises of the cited Law imply but do not state is
written out as a premise or a condition rather than proven where it is
read. A read of the typed fragment names a fact as its witness
(SCHEMA-076), and an implied bound is none.

## Which Laws are mathematical

A Law over `bool`, `@N`, `@Z` and collections of these can be read as C++
through Clang or with the grammar of mathematical Laws, and each reading
has evidence of its own: a Law proven as a mathematical one is no Law of
the C++ reading, and only a mathematical proof passes a type, as in
`let e = same(@Seq<@Z>, q);`. At first the form of the Law decided alone,
apart from a proof that is one application of a mathematical Law. A longer
proof that named such a Law was refused as an ill-formed C++ expression or
as naming nothing, and no message said that a named premise would have
changed the reading. Now the evidence that the proof names decides as well
(SCHEMA-008).

Which earlier Laws are claims is known only when they are checked, because
a Law that is mathematical by its form can still be proven through its
concrete form, and the C++ reading holds that. The driver therefore leaves
such a Law as written until its turn comes. Three ways were not taken.
Looking for a type among the arguments misses a proof that names a claim
without one. Reading every Law as mathematical whose proof names a Law of
that form changes the reading of Laws that are accepted in the C++ one.
Reading the statement under SCHEMA-099, as a citation does, would accept
`0`, `/` and `%`, but that rule leaves the definedness of the statement to
the check of the Law as C++, and here there is none. They are refused with
the form to write instead.

## Soundness

Each step is a derived rule.

* `intro` on a binder is universal introduction. The binder is fresh
  because premises are rebased past its slot.
* `intro` on an antecedent is implication introduction.
* `lemma` is a cut: from `Γ; H ⊢ L` and `Γ; H, L ⊢ G` conclude `Γ; H ⊢ G`.
* `assumption` is the hypothesis rule.

`TypedLawReplay.written_sound` proves the composition over a dependent
context, where an opened binder extends the environment by a member of its
domain and no domain is assumed inhabited. `TypedLawReplay.pure_cut_sound`
proves the executable check that the extracted checker runs again for
propositional sequents. Both are closed under the global context
(`AuditTypedLawReplay`, `ReplayAudit`).

## Trust, diagnostics and compatibility

The trusted computing base gains the step rules of the reader, about forty
lines, and no kernel rule. A body cannot name a trusted Law, because a
mathematical Law is never trusted. Certificates of Laws without a body, and
of a body that is one `exact`, are unchanged. A refused statement is
reported at the statement. `rewrite`, `contradiction`, `cases`, `decompose`
and `induction` are refused by name in a mathematical Law until their steps
are specified.

## Alternatives rejected

* Lowering the body to the textual path of ordinary Laws. That path has no
  typed binders and cannot state a Law over an abstract carrier.
* One kernel proof term for the whole body. It would move proof search
  results across claims and make each certificate depend on the proof of
  another. A cut keeps every claim independently checkable.
* A tactic that guesses the term. The search space is the term algebra.
