# RFC 0023: Existential quantification

## Status

Accepted. Implemented as described in `docs/STATUS.md` ("existential
quantification", "Existential introduction/elimination"). Normative text:
`docs/SPEC.md` §9, EXISTS-001 to EXISTS-005; the calculus: `docs/KERNEL.md`
sections 7, 10 and 11, rules 16 and 17; semantics: `docs/FOUNDATIONS.md` 25;
syntax: `docs/GRAMMAR.md` §28, unchanged; trust impact: `docs/TRUST.md`
(TCB-CORE-003, TCB-LOGIC-004). The formal core becomes `cppl-core-0.10.0` and
the kernel `cppl-kernel-0.10.0`. The Coq model of `formal/rocq` mechanizes the
same two rules separately.

## Summary

`exists (T x) { P }` was specified and parsed but refused. It now reaches the
kernel as a new proposition former, `Exists(T, P)`, with `P` under one more
binder, exactly as `Forall` binds. Two primitive rules check evidence for it:

- **Introduction** names a concrete witness `t : T` and evidence for `P[t]`.
- **Elimination** opens checked evidence for `Exists(T, P)` to conclude a goal
  `Q` from evidence for `Forall(T, P -> shift(Q, 1, 0))`, a premise the kernel
  states itself.

Untrusted automation proves an existential only by constructing a witness and
proves things from an existential premise only by opening it. A failed search
proves nothing. The quantifier and every witness erase completely.

## Motivation

Contracts and laws often state that some value exists without naming it: a
precondition that its argument is a successor, or a postcondition that its
result has a predecessor below a bound. Without `exists` these had to be
written as a computation or a universal claim about a helper, or not at all.
`SPEC.md` §9 has always defined the quantifier. Only the calculus lacked it.

## Goals

- `exists` in laws, proof declarations, `expects` and `ensures`, with the
  binders and refinements a `forall` accepts (EXISTS-001).
- Kernel-checked witnesses. No existential is ever believed (EXISTS-004).
- Existential premises usable without letting their witness escape
  (EXISTS-005).
- `exact` evidence for an existential, from a proof or an assumed premise.
- Complete erasure (EXISTS-002).

## Non-goals

- A `witness` statement or any other source syntax for naming a witness
  (EXISTS-003).
- A source statement that opens an existential and names its witness. Only
  automation opens existential premises.
- Witness search in the kernel, or witnesses from a solver's model.
- Existentials in loop invariants. These stay refused, as universals are.
- Binders over structures or other types without a formal model, as for
  `forall`.

## Proposed syntax

No change. `GRAMMAR.md` §28 has always admitted:

```cpp
law successor_exists(unsigned x)
    expects (x > 0u)
    proves (exists (unsigned y) { Eq<unsigned>(x, y + 1u) });
```

## Static semantics

### The core

`Exists(T, P)` is well formed when `T` is a supported binder type and `P` is
well formed under one more binder. Substitution, shifting, printing, ordering,
hashing and validation pass under it as under `Forall` (`KERNEL.md` 7, 8).

### Rule 16: existential introduction

```text
Γ ⊢ Exists(T, Q) prop    Exists(T, Q) = P    Γ ⊢ t : T    Γ; H ⊢ e : Q[t]
-------------------------------------------------------------------------
                 Γ; H ⊢ exists_intro(T, t, Q, e) : P
```

The evidence restates the existential and names the witness. The kernel
rebuilds the existential from the restatement, validates it and compares it
structurally with the goal. It requires the witness to have exactly the binder's
type, and checks `e` against its own substitution of the witness. A goal of the
form `Exists` reached with any other evidence, other than a hypothesis or an
elimination, is rejected.

### Rule 17: existential elimination

```text
Γ ⊢ Exists(T, Q) prop    Γ; H ⊢ e1 : Exists(T, Q)
Γ; H ⊢ e2 : Forall(T, Q -> shift(P, 1, 0))
-------------------------------------------------
Γ; H ⊢ exists_elim(Exists(T, Q), e1, e2) : P
```

The premise owed by `e2` is computed by `existential_premise` in
`kernel/src/proof.cpp`, never read from the evidence. Shifting `P` past the new
binder means `P` cannot name the witness. So `e2` must hold for every value
satisfying `Q`, and nothing concluded depends on which witness `e1` used. The
rule is sound because `e1` supplies some such value (`FOUNDATIONS.md` 25).

### Lowering

The bridge carries `exists` as its own node through elaboration and the
verification IR. Several binders nest outermost first. A refined binder's
membership is lowered differently by quantifier:

- under `exists`, it is conjoined with the body, so the witness owes it;
- under `forall`, it is a premise of the body.

### Automation

The prover in `compiler/automation` is untrusted. Every proof it returns is
checked by the kernel.

- **An existential goal** is closed by a premise that equals it, or by trying
  witnesses in order:
  1. terms solved from an equation in the body (`v + c == t` gives `t - c`, and
     `v - c == t` gives `t + c`);
  2. closed subterms of the body;
  3. sides of premise equalities;
  4. variables in scope;
  5. `0`, `1`, `-1` for signed types, and the type's least and greatest values.

  Each candidate must have the binder's type. A search tries at most 24
  candidates per existential and 48 in all.
- **An existential premise**, alone or as a conjunct, is opened once through
  rule 17. The goal is then proven for a fresh variable satisfying the body.
  Opening it again, or concluding something about the witness, cannot happen,
  because the goal is shifted past the witness.

Not finding a witness leaves the obligation `UNRESOLVED` (EXISTS-003).

## Runtime semantics

None. An existential states a proposition and generates no search, storage or
code.

## C++ interoperability

`exists (params) { body }` is projected as a lambda for Clang to resolve the
binder types and body, as `forall` is, and the lambda is erased.

## Safety

Introduction is decided by the witness and the evidence the kernel checks.
Elimination is decided by a premise the kernel states. Malformed evidence fails
closed and is reported as malformed:

- an unbound witness;
- a binder of unsupported type;
- a restated existential that is not an `Exists`.

Mismatched evidence is reported as a shape mismatch:

- another binder or body;
- a witness of another type.

## Trust impact

Two primitive rules are added to the checker (TCB-CORE-003), so its rule count
is seventeen. No axiom, trusted law or new trust category is added. The witness
search is outside the trusted base. Both rules are checked against the finite
model oracle like every other rule.

## Erasure

The quantifier, its binders and every witness are proof-only. The erased
program is the same text and code as its hand erasure
(`tests/fixtures/equivalence/existential.cpp` and its reference).

## Diagnostics

The kernel reports which check failed:

- the restated existential is not the goal;
- the witness has another type;
- the evidence opened is not an existential;
- an existential goal was reached without a witness.

The frontend refuses `exists` with no binder ("exists requires at least one
binder") and binders without a formal model. An existential with no witness is
reported as an `UNRESOLVED` obligation.

## Alternatives considered

- **A `witness` statement.** `SPEC.md` EXISTS-003 excludes it from the source
  language.
- **Defining `exists` as not-forall-not.** The core has no classical reasoning,
  so this would not yield a witness, and it would make every existential depend
  on reasoning by contradiction.
- **Elimination evidence that states its own premise.** Rejected because a
  producer could state a premise that lets the witness escape. The kernel
  states it, as it states induction's base and step.

## Testing strategy

- `tests/kernel/existential_test.cpp` covers:
  - valid introduction and elimination;
  - a false witness, a mistyped witness, another binder or body;
  - an escaping witness;
  - malformed evidence;
  - a property test over every 4-bit witness.
- The model oracle, the proof generators and the proof fuzzer exercise both
  rules.
- Eight entries in `scripts/test-mutations.sh` disable each new check.
- End to end:
  - `tests/e2e/existential.sh` covers proven laws, proofs, contracts and a call
    precondition, with no trust, in three standard modes;
  - `tests/negative/existential.sh` covers the refusals;
  - `tests/e2e/erasure_equivalence.sh` and a refused twin cover erasure.

## Compatibility

Every proposition that was well formed before is still well formed and has the
same meaning. Verification interfaces are bound to the kernel and core
versions, so an interface written by an earlier build is refused rather than
read.

## Unresolved questions

- A source statement to open an existential and name its witness.
- Witnesses taken from a decision procedure's model.
- Existentials in loop invariants.
