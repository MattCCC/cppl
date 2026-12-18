# 20. AI invariant

AI-generated:

- code
- proofs
- Laws
- refactors
- architecture
- documentation
- migrations

must be independently checked.

An AI's explanation, confidence, or chain of reasoning has no formal authority.

This applies to all agents modifying this repository.

Never treat your own reasoning as proof.

---

# 21. Caching and determinism invariant

Verification must be reproducible and cache-safe.

Do not introduce proof results dependent on:

- hash-map iteration order
- filesystem ordering
- unstable addresses
- thread timing
- wall-clock time
- unrecorded random solver seeds

Cached proof results must be invalidated by every semantic dependency, including where relevant:

- theorem statement
- implementation
- imported Laws
- imported proofs
- type definitions
- formal-core version
- kernel version
- solver trust mode
- target semantics
- C++ standard mode

Prefer content-addressed proof artifacts.

Stale proof acceptance is a soundness bug.

---

# 22. Provenance invariant

Formal facts should retain provenance such as:

```text
definitionally derived
kernel-proven
solver-derived
runtime-validated
trusted
foreign
unsafe
```

Do not flatten provenance prematurely.

Trust reports, diagnostics, and assumption closure depend on it.

---

# 23. Fail-closed invariant

When verification encounters:

- unsupported semantics
- unknown proof construct
- corrupt cache
- malformed artifact
- unknown artifact version
- solver failure
- incomplete semantics
- internal inconsistency

default to:

```text
reject
or
UNRESOLVED
```

Never:

```text
assume valid
```

---

# 24. Tests are not proofs

Tests are valuable for:

- implementation correctness
- regression prevention
- compatibility
- performance
- integration

But passing tests do not establish universal Laws.

Assertions are not proofs.

Fixtures are not proofs.

No test result may be promoted directly to `PROVEN`.

For proof features, both positive and negative tests are mandatory.

Every soundness regression must receive a permanent regression test.

A passing suite is not evidence that the suite would notice a broken kernel.
`make test-mutations` disables one soundness check at a time in a disposable
copy of the tree and reports any mutation the tests fail to catch. A survivor
names a rule of the proof system that nothing is testing.

Its anchors are exact source strings. Reformatting the code one names stops
that check from being tested, so the run refuses to start on a stale anchor
rather than reporting it as a pass. `docs/MUTATION_TESTING.md` is the policy:
when an entry is required, how it is written, and what may count as an
equivalent mutant.

---

# 25. Concurrency and exceptions

Do not apply sequential proof rules blindly to concurrent code.

Until concurrency semantics are implemented:

```text
reject
isolate
or mark UNSAFE/TRUSTED
```

Likewise, do not assume every function returns normally.

Exception semantics must eventually distinguish:

- normal return
- exceptional exit
- non-returning behavior

Unsupported exception behavior must not receive invented proof semantics.

---

# 26. No soundness tradeoffs for performance

Verification performance matters.

Soundness matters more.

Never introduce:

- unsound fast paths
- approximate proof checking
- incomplete cache invalidation
- solver shortcuts that bypass the kernel
- unsafe semantic simplifications

Prefer:

```text
slower and sound
```

over:

```text
faster and occasionally wrong
```

---

# 27. No permanent architecture debt

Temporary prototype bridges may exist only when explicitly labeled.

A temporary bridge must:

- be isolated
- be documented
- have a replacement path
- not become the semantic source of truth
- not expand silently into permanent architecture

Prefer production-grade architecture when feasible.

Do not duplicate proof semantics across languages or components unless one side is generated or independently checked.

---

# 28. Dependency invariant

Every dependency must justify:

- necessity
- maintenance quality
- license compatibility
- security impact
- determinism impact
- build impact
- TCB impact

Dependencies inside the proof kernel should be especially rare.

Do not add a large framework to save a small amount of trusted code.

---

# 29. Serialization invariant

Any serialized proof/core format must be versioned.

Deserialization must treat input as untrusted.

Malformed or unknown proof data must fail closed.

Do not manually patch generated proof artifacts.

Fix the generator or source of truth.

---

