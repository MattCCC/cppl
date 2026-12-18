# 7. Proof kernel rules

Kernel code must prioritize:

- simplicity
- determinism
- explicitness
- auditability
- exhaustive handling
- dependency minimization
- negative testing

Do not add to the kernel:

- hidden global state
- heuristic acceptance
- parser recovery
- solver-specific shortcuts
- unrelated compiler functionality
- approximate equality
- silent fallbacks
- complex framework machinery

Malformed proof input must fail closed.

Unknown proof forms must fail closed.

Ambiguous proof states must not be guessed.

Inside the kernel, boring code is preferred over clever code.

---

# 8. Soundness invariant

Nothing may allow false propositions to become accepted proof evidence.

In particular, protect against:

- proof forgery
- nontermination
- hidden axioms
- unsafe memory
- stale proof caches
- unchecked solver results
- malformed proof artifacts
- invalid equality
- invalid substitution
- invalid induction
- unsound normalization

The following must remain impossible:

```text
Proof<False>
```

without a contradiction already present in explicit trusted assumptions.

Soundness bugs are security bugs.

Follow `SECURITY.md`.

---

# 9. Termination invariant

Proof-producing computation must not derive evidence through divergence.

Never permit:

```text
nonterminating computation
    ↓
arbitrary proof
```

Any change affecting:

- recursion
- normalization
- proof evaluation
- induction
- well-founded recursion
- termination measures

requires soundness review.

Termination-checker bypasses are security-sensitive.

---

# 10. Equality invariant

Do not blur:

```text
definitional equality
```

and:

```text
propositional equality
```

Definitional equality must follow the specified normalization/conversion rules.

Do not make equality more permissive merely to discharge failing proofs.

Never silently treat:

- textual equality
- AST-shape similarity
- approximation
- solver convenience
- heuristic equivalence

as logical equality.

Changes to equality semantics require:

- `docs/SPEC.md` update
- RFC when substantial
- positive tests
- negative tests
- soundness review

---

