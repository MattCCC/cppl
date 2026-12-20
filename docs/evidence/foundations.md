# Evidence for the mathematical foundations

[Implementation status](../STATUS.md#mathematical-foundation-status) ·
[Core calculus](../KERNEL.md) · [Mathematical interpretation](../FOUNDATIONS.md)

## Propositions as types

In [ProofJudgments.v](../../formal/rocq/ProofJudgments.v), a value of
`derivation C G H P` contains an evidence term, a check that the proposition
is well formed, and a check of the term against that proposition. The
indices record the context, variables, hypotheses with their binding depths,
and goal. The closed case `proof_of C P` implements the Curry–Howard
interpretation in section 11 of FOUNDATIONS.md.

`check_evidence_exact` relates construction of a closed proof to acceptance
of the very same term by the modeled checker. `recheck` recovers the check
from any inhabitant. `proof_meaning` interprets it in every model of the
context. In particular, `false_empty` requires such a model. An inconsistent
set of trusted premises cannot establish that requirement.

Implication abstraction and application, pairs and projections, injections
and case analysis, and elimination of falsity construct checked terms.
Source declarations use the [ordinary proof pipeline](proofs.md). The native
kernel retains sole authority over evidence and assumption dependencies.
These constructions add no runtime proof type or trusted inference rule.

## Dependency, equality and induction

| Judgment | What the implementation checks | Regression coverage |
| --- | --- | --- |
| [Indexed refinements](refinements.md#families-and-indices) | The carrier stays fixed. Universal application substitutes a typed argument. A refined application also needs membership at that argument. Existential introduction checks its witness and elimination shifts the outside goal past the local binder. | `e2e_dependent_signatures`, `e2e_refined_quantifiers`, `kernel_existential_test` |
| Typed equality | Transport checks the equality, the proposition with a bound variable and the substituted premise. Symmetry, transitivity and congruence follow from reflexivity and transport. A symbolic index can occur in both a guard and its conclusion. | `unit_formal_equality_test`, `unit_quantified_propositions_test`, `e2e_foundation_judgments` |
| [Induction](proofs.md#induction) | The base and successor must prove the checker's instances of the same family. The unsigned step stops below the maximum. The mathematical natural rule needs the nonnegative guard over integers. | `kernel_induction_test`, `e2e_induction`, `negative_induction` |

The [Rocq examples](../../formal/rocq/FoundationExamples.v) include a
dependent witness and refusals for a different witness, an escaped local
fact, signed machine induction and a missing natural guard. The native
quantifier test reverses the endpoints in a generated transport under
two binders and checks that the kernel refuses the corrupted term.

## Hoare triples

[Hoare.v](../../formal/rocq/Hoare.v) defines executions independently of
verification conditions. The postcondition can inspect both the entry
state and the final state. `requires_sound` and `verified_triple` prove
that every modeled execution from an admitted entry avoids a fault and
satisfies its exit condition. An undefined test or disabled operation
has a fault outcome. A frame requires evidence of stability.

Assignment updates the state used by the continuation. A loop owes its
invariant on entry and every back edge, including `continue`. A `break`
uses the state at the exit. A call requires the callee's precondition,
binds a result only on normal return and propagates exceptional exits.
`checked_return` derives a contract for a typed pure term of one argument
from checked evidence for the postcondition with the result substituted.

This is partial correctness. [Runtime definedness, control flow and
termination](control-flow.md) have separate obligations in the compiler.
The proofs concern the specified models. The [native correspondence
work](../STATUS.md#native-kernel-refinement-m7) and release audit cover
additional claims.

## Reproducing the checks

Run `make rocq-module MODULE=AuditFoundations` with the pinned Rocq
toolchain. [AuditFoundations.v](../../formal/rocq/AuditFoundations.v) checks
the assumptions of 46 declarations, including the examples. The repository
audit pins their statement digests.

The [end-to-end test](../../tests/e2e/foundation_judgments.sh) compiles
[one example](../../tests/fixtures/foundation_judgments.cpp) in C++17,
C++20, C++23 and C++26. It requires independent replay of all 18 obligations
without trusted premises and executes both native and erased programs.
It checks a near-maximum unsigned input and an exceptional exit.
The [transport](../../tests/fixtures/negative/foundation_transport.cpp) and
[contract](../../tests/fixtures/negative/foundation_contracts.cpp) failures
must produce diagnostics and leave no object or evidence file. The
`quantified-rewrite-scope` mutation forces premature binder introduction.
Both the unit and end-to-end tests detect it.
