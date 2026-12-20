# Interpreting bag operations

`run.sh INPUT.ir OUTPUT_DIR` accepts a complete partition or a selection
authenticated against the pinned reference. The decoder reads the typed
prefix tree in field five, using de Bruijn indices and explicit instance
arguments. The pin covers all seven fields including proof operands.
Unknown terms produce a single rejection for the original D1 name.
An invalid partition, for example repeated names, fails the run.

For a multiset of integers, the basic representation is a finite map from
values to natural counts. An absent key has count zero. Stored zero and an
absent key denote the same multiplicity. Equality and order compare counts
pointwise. Subset compares positive counts. A Finset observation records
only presence, and its coercion back has unit multiplicity.

A list can witness the multiplicities of a bag. Its order is unobservable
through the bag operations. Prefix counters count all occurrences,
including all preimages of a non-injective map. With a representative as
input, the operations used on the representative factor through list
permutation. The auxiliary histogram is constrained at every value.
Cardinality of the support uses another representative with counts exactly
zero or one. Addition and multiplication folds specialize commutative
monoid instances to the respective integer operations. A partial map
contributes one count for each successful match. Every payload access
is guarded by membership of the input key. A dependent map uses the
underlying value under the source predicate and its membership proof.

Erasing a source value before mapping removes one copy of its image
only when that source value occurs. Another preimage cannot trigger
removal. Sum and product over an erased bag skip the first matching
occurrence in a representative by contributing the neutral element.
All further copies contribute normally. The Lean prefix equations
connect that computation to list erasure and hence to bag erasure.

Commutative associative folds specialize the operation to
`x + y + shift` for an arbitrary integer shift. Left and right commutative
folds specialize the action to adding an integer weight for the element.
The accumulator is the initial value plus the sum of those increments.
The Lean checks prove the class laws and the resulting fold formula
independently of the chosen representative. Swapping the arguments
requires the opposite commutativity instance of the same operation.
The monoid fold checks the operation, its neutral element and both
superclass paths for associativity and commutativity. Extrema of lists
use natural-valued histograms, including for the dual order.
No order-dependent list
extraction or general noncommutative operation is inferred.

Bounded integer intervals use the exact open or closed endpoint tests.
Natural ranges have count one below the bound and zero elsewhere.
Supremum specializes to naturals with bottom zero. Infimum uses the dual
order on naturals with top zero. In either case the encoded extremum is
an upper bound in the ordinary order and either zero or attained.

Natural gcd and lcm use divisors and multiples respectively. Their
universal properties apply to every occurrence with positive count.
Equality tests use both inclusions, and divisibility uses the inclusion
in the corresponding direction. The remainder test guards a zero
divisor explicitly. Natural normalization is the identity.

Insertion adds one occurrence even on a hit. Membership in a powerset
tests multiset inclusion, with an additional cardinality test for a
fixed size. It makes no claim about the multiplicity of a submultiset.
Product counts multiply the counts of both coordinates. For bind, a
finite map of histograms denotes a function returning an empty bag on
missing inputs. A join takes a representative of the outer bag of
histograms. Both observe only the sum of all contributing counts at
each key. Permuting either domain leaves the observation unchanged.

A disjoint sum keeps two independent counts at each integer. A tag selects
the side for membership. Equality and order compare both counts, including
when the payloads coincide. For strict order the reverse comparison must
fail somewhere. A function out of the sum has separate maps for the two
injections. Its output counts add all preimages on both sides.

Attaching a membership proof preserves occurrences. Projection back to
the payload forgets only the proof. Inserting a missing value increases
cardinality by one and leaves existing multiplicities unchanged on a hit.
The supported observations of `toList` are invariant under permutation.
They include length, emptiness, equality with a singleton and commutative
integer folds. Two observations can coincide in the model. A reflexive
target does not establish a general theorem about Lean's chosen list.

The natural antidiagonal at `n` has count one at `(i,j)` exactly when
`i + j = n`. Membership and absence of duplicates jointly establish this
formula. The two coordinates have separate natural binders. Swapping them
reverses the lookup. A successor in either coordinate requires a positive
output there before the decoder takes the predecessor. Each explicit
cons adds its own occurrence. The tuple construction of arbitrary arity
is a different operation.

See `Bridges.lean`, `Order.lean`, `Observations.lean`, `Divisibility.lean`
and `Composition.lean` for Lean checks.
They justify operation correspondences. The awk implementation itself
is outside the proof kernel.

## Verification of both families

From the repository root, run `bash tests/support/bounded.sh bash
tools/math/families/multiset/check-bridges.sh` for both sets of bridges.
Run `source-check.sh` the same way to replay the public theorems with
the repository's Lean extractor and compare D1 bytes. Its log records
upstream dependencies. This step gives no C++L proof status.

For a full partition use `bash tools/math/families/multiset/replay.sh
FAMILY INPUT.ir FRESH_OUTPUT RENDER_DIR`. Supply a render of the existing
library with both original and translated views. The script runs the
family checker, reconstructs the distinct candidates, replays duplicate
statements in disjoint rounds, retries timeouts individually and checks
the proof batches independently. Each worker retains failure diagnostics.
The `audit/coverage.tsv` columns are D1 name, stage, outcome and generated
ID or a dash. Only unique rechecked statements retained by both views
enter `shortlist.tsv`. A timeout remains unresolved. No script publishes
or modifies the library.
