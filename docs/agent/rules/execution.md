# 11. Runtime semantics must match proof semantics

A proof about executable code is meaningful only if the proof model corresponds to actual runtime behavior.

Do not prove using idealized semantics and emit materially different C++ semantics.

Pay particular attention to:

- integer overflow
- signedness
- conversions
- shifts
- floating point
- object lifetime
- pointer provenance
- references
- aliasing
- mutation
- moves
- destruction
- exceptions
- atomics
- data races
- FFI

If behavior is not soundly modeled:

```text
reject
or
UNSAFE
or
UNVERIFIED
or
explicitly TRUSTED
```

Do not guess.

---

# 12. Undefined behavior and memory invariants

Verified C++L must not silently rely on undefined behavior.

Relevant classes include:

- signed overflow
- invalid shifts
- division by zero
- out-of-bounds access
- null dereference
- invalid pointer arithmetic
- use-after-free
- lifetime violations
- invalid references
- invalid casts
- uninitialized reads
- aliasing violations
- data races

Do not introduce a simplified memory model that contradicts C++ object semantics.

Remember:

```text
pointer != integer
reference != non-null pointer
move != copy
lifetime != optional metadata
destruction != irrelevant cleanup
```

Never claim memory guarantees beyond the current verified model.

---

# 13. Machine arithmetic invariant

Never silently switch between:

```text
mathematical integer
```

and:

```text
machine integer
```

Proof semantics must match execution semantics.

Overflow policy must be explicit.

Bitvectors and unbounded integers are not interchangeable.

Floating-point reasoning must also remain explicit.

Do not reason about IEEE floating point as real-number arithmetic unless formally justified.

---

# 14. Clang integration invariant

Do not unnecessarily reimplement C++ semantics.

Prefer Clang for:

- parsing ordinary C++
- name lookup
- overload resolution
- template instantiation
- standard conversions
- declarations
- constexpr behavior
- source locations
- ABI-relevant information

Default architecture:

```text
C++L extension layer
+
Clang semantic information
+
C++L verification pipeline
```

Do not fork Clang merely because integration is inconvenient.

A Clang fork requires explicit architectural justification.

---

# 15. Verification IR invariant

The Verification IR must separate:

```text
surface syntax
```

from:

```text
formal meaning
```

The VIR should be:

- deterministic
- typed
- explicit
- serializable
- hashable
- independent of irrelevant syntax
- suitable for proof generation
- suitable for caching
- suitable for diagnostics

Do not leak arbitrary frontend representation details into the logical core.

Avoid duplicated semantic implementations.

There should be one authoritative logical representation.

---

