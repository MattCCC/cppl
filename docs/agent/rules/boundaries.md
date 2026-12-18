# 16. Proof erasure invariant

Proof-only information must normally have zero runtime cost.

Erasure may remove:

- proofs
- ghost values
- theorem-only values
- compile-time-only indices
- proof-search artifacts

Erasure must not remove:

- required runtime validation
- runtime data
- observable effects
- ABI-relevant data
- safety checks needed for dynamic input

Required invariant:

```text
runtime behavior before erasure
=
runtime behavior after erasure
```

for the executable semantics being modeled.

Any erasure change requires dedicated regression tests.

Do not solve compile-time theorem problems by introducing a mandatory theorem runtime.

---

# 17. Runtime validation invariant

Dynamic validation is allowed when values cannot be known statically.

Example:

```text
external input
    ↓
runtime validation
    ↓
verified refined value
```

Do not represent this as compile-time proof.

Preserve its status as:

```text
RUNTIME-CHECKED
```

where relevant.

Runtime validation is not a theorem runtime.

---

# 18. Unsafe, trusted, and FFI boundaries

Foreign and unsafe code is not automatically verified.

This includes:

- C
- Objective-C++
- JNI
- N-API
- OS APIs
- inline assembly
- device drivers
- GPU APIs
- external native libraries

Verified code may rely on such code only through:

- verified specification
- runtime validation
- explicit trusted contract
- explicit unsafe boundary

Unsafe code must not manufacture proof evidence.

Trusted assumptions must remain visible transitively through every dependent Law.

---

# 19. Automation invariant

SMT solvers, tactics, search, rewriters, simplifiers, and AI are proof producers.

They are not automatically trusted authorities.

Do not treat:

```text
solver returned SAT/UNSAT
```

as:

```text
kernel-checked theorem
```

unless `TRUST.md` explicitly says that solver is trusted.

Counterexamples may disprove universal claims.

Failure to find a counterexample does not prove a theorem.

Never implement:

```text
no counterexample found
→
PROVEN
```

---

