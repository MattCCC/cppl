# Scaling theorem reuse

The reference was [Rattle at 3237c149](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib).
Its reported 230,852 uses a particular Mathlib revision and excludes
categories such as tactic declarations. A count of imported Lean theorem
constants from a different release has a different denominator.

The [translation design](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/tools/translate/README.md)
describes explicit arguments, universe handling, dependency closure,
conversion traces, pruning and splitting large proofs. The [build description](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/DETAILS.md)
separates corpus generation from narrower consumer targets and records
assumption information. The [trust discussion](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/TRUST.md)
identifies a separate question about what translated definitions mean.

Three choices have immediate practical value here.

* Index the compiled environment once. Keep fully qualified identities,
  resolved instances and separate type and proof edges. This makes an
  operator change visible even when two surface expressions print alike.
* Use small import profiles. Group unsupported signatures by operation
  and domain before investing in proof automation. A shared translation
  for a mathematical operation can unlock many statements. The pinned
  profile currently accepts the concrete scalar fragment. Higher-order
  structures and abstract typeclass operations are deferred.
* Reconstruct in batches. Retain the exact source records and the
  surviving evidence separately. A failed translation cannot be repaired
  by importing the original proof or its assumptions. The C++L kernel
  only sees evidence for the C++L proposition.

The largest remaining gap is semantic coverage. General filters, topology,
abstract algebra and dependent finite types would require reviewed models
or additional language support. Counting those declarations as reusable
would hide that gap. A useful next experiment within today's domains is
to group the replay failures by operation and compare alternative existing
proof strategies against the same fixed statements.

The reference project is used only for this comparison. All executable
stages read original proof-assistant environments or their pinned records.
