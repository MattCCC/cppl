# Refinement storage invariants

- Every write to refined storage, including a verified call effect, must use the
  common refinement-crossing predicate machinery.
- A refinement fact belongs to a logical value version, never to a variable name.
- Possible mutation through an alias invalidates dependent observations unless
  evidence establishes the new value's predicate. Const references are not a
  global immutability guarantee.
- Ordinary C++ binding, type identity, access and conversion semantics come from
  Clang. Storage and logical values are separate concepts.
- No cast automatically preserves semantic refinement information, and no
  reference or pointer operation manufactures proof.
- No syntax-specific refinement subsystem may bypass shared read/write/effect
  infrastructure. New writes must also participate in loop mutation discovery.
- A callee's post-state is usable only after its own contract and the call's entry
  obligations are proven. Repeated actual aliases share a post-state version.

---

# Storage and memory invariants

These govern the generic storage model (`docs/SPEC.md` 12.10, RFC 0014). It is
generic on purpose: refinement types consume it and must never define it.

- Storage is modeled as places, regions, capabilities and versions. A place is
  never a value, never an address, and never reaches the kernel as a term. A
  refinement fact belongs to a version of a place, never to a source name.
- Every read resolves a place to its current version, provenance and valid
  facts through one shared mechanism. Every write goes through one shared path:
  prove the target writable, prove the value satisfies the target storage's
  refinement, establish a new version, invalidate what may alias it. No access
  form gets its own read or write.
- Non-nullness does not imply dereference validity. Nothing about a pointer's
  value, and nothing a decomposition provider states, may establish a
  capability. A provider states states and never lifetime, provenance,
  dereferenceability, bounds, initialization, ownership or uniqueness.
- Disjointness is proved, never assumed, and only from Clang-resolved
  distinctness. Type-based aliasing must not be used to justify a proof: it
  presupposes the undefined-behavior freedom the proof has not established.
  Where distinctness is unproved, invalidate. False rejection is preferable to
  a stale unsound fact.
- A capability is established by a proven obligation or by an explicit,
  recorded `trusted` boundary, and by nothing else. A failed capability
  obligation is a diagnostic, never a silent downgrade to an assumption.
- An unverified call is never assumed pure. A fact invalidated by an effect is
  re-established only by a proven postcondition, never by a summary asserted
  without proof and never by refinement spelling alone.
- No cast automatically preserves semantic refinement, and no reference,
  pointer, subscript or member operation manufactures proof.
- Storage, capabilities and versions are proof-only. They introduce no runtime
  check, tag, metadata, wrapper type, temporary or layout change.
- Capability tracking lives in the correspondence layer and carries a stated
  TCB delta (`TRUST.md` 15). Do not report it as zero, and do not move it
  into the kernel: it is a decidable flow analysis, and the kernel would grow
  without checking more.

---

# Path and value-provenance invariants

- A path-sensitive value must preserve its branch provenance through local
  bindings and through later logical-value resolution. Binding a conditional to
  a local must not collapse it into one opaque term when a later obligation
  needs the facts of the arm a route takes.
- A read of a logical version must not discard proof-relevant provenance. A read
  denotes the value its version was given, resolved transitively.
- Transitive logical-version resolution must be generic, never a fixed number of
  hops. It must respect version boundaries, so a version established after a
  mutation is never confused with the one before it, and it must terminate: a
  version's value reads only versions established before it.
- Condition elaboration must model C++ short-circuit semantics exactly. `&&`,
  `||` and `!` in a verified condition are elaborated into the routes they
  select between, recursively, never rewritten as Boolean values or flattened.
- No Boolean condition handler may introduce a fact from an operand that is not
  guaranteed to have executed on that route. The route where `A && B` fails is
  the union of `!A` and `A && !B`; it must never be represented as one route
  supposing both operands false. The route where `A || B` holds is likewise a
  union and establishes neither side on its own.
- Route splitting and proof composition derive branch structure separately and
  must agree. A route's conditions correspond to the `select` nesting of the
  body's lowered value, because that nesting is what the proof is composed over.
- Added proof power must never add a fact. Every new route split requires
  adversarial cases showing that a failing arm still rejects.

---

