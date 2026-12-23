# CPPL Math: mathematical laws

The 45 headers contain 6,232 laws. The CPPL driver reconstructs their proofs
from the declarations, and `cppl-recheck` independently accepts all 6,232
obligations without trusted premises. Proof evidence is generated locally.

For rapid local checks of proposed changes, see
[checking only changed laws](IMPORT.md#checking-only-changed-laws).
For candidate review, [batch counterexample search](screen/README.md)
supports both CPU and OpenCL GPU execution.

| Include under `cppl/math/` | Laws | Examples |
| --- | ---: | --- |
| algebra.hpp | 269 | Integer cancellation, inequalities and sign rules |
| algebra_2.hpp | 74 | Products, factors and cancellation over integers |
| algebra_order.hpp | 213 | Integer lattice laws and absolute differences |
| natural_algebra.hpp | 207 | Natural arithmetic and order |
| natural_algebra_order.hpp | 166 | Natural subtraction and extrema |
| integers.hpp | 287 | Exact identities, order, parity, signed quotient and remainder |
| integers_2.hpp | 75 | Natural and signed products, inequalities and squares |
| fixed_integers.hpp | 192 | Bounded signed and unsigned arithmetic, division and conversions |
| binary.hpp | 51 | Positive binary arithmetic, predecessor and subtraction |
| positive_arithmetic.hpp | 94 | Strictly positive magnitudes, comparisons and extrema |
| natural_arithmetic.hpp | 155 | Parity, halves, divisibility and remainder bounds |
| signed_arithmetic.hpp | 129 | Integer parity, signed quotients and conversions |
| naturals.hpp | 280 | Cancellation, bounded and saturating subtraction, division and parity |
| naturals_2.hpp | 117 | Predecessors, doubling and strict inequalities after subtraction |
| order.hpp | 283 | Extrema, sign, distance and signed division bounds |
| order_2.hpp | 138 | Divisibility, quotient bounds and signed order |
| conversions.hpp | 161 | Casts, round trips, bounds and absolute differences |
| boolean.hpp | 293 | Boolean algebra, disjointness, quantifiers and ordering |
| boolean_2.hpp | 72 | Complements, disjointness and symmetric difference |
| collections.hpp | 31 | Extensionality, prefix induction, inverse permutations, sums and products |
| bits.hpp | 22 | Unsigned masks, carry, parity and shifts |
| finite_sets.hpp | 268 | Membership, disjointness, strict inclusion and symmetric difference |
| finite_sets_2.hpp | 278 | Images, preimages, maps on sets, insertion and complements |
| maps.hpp | 76 | Lookup, fallback, insertion, erasure, filtering and composition |
| indices.hpp | 147 | Bounds, reversal and index shifts after insertion or deletion |
| intervals.hpp | 211 | Integer interval endpoints, intersections, splits and translations |
| intervals_2.hpp | 107 | Natural bounds, finite intervals, predecessor, union and disjointness |
| sequences.hpp | 287 | Slicing, membership, indexing, subsequences and updates |
| sequences_3.hpp | 154 | Appending, slicing, membership and pairwise relations |
| sequences_2.hpp | 161 | Pairwise relations, search, array slices and swaps |
| multisets.hpp | 175 | Multiplicity, erasure, union, intersection and integer intervals |
| multisets_2.hpp | 44 | Disjointness, addition, counts and erasure |
| multisets_3.hpp | 32 | Erasure, intersection, multiplicities and sums |
| multisets_4.hpp | 68 | Duplicate-free multisets, folds and unions |
| vectors.hpp | 156 | Fixed lengths, indexing, extraction and updates |
| vectors_2.hpp | 39 | Counting, array views, append and extraction |
| vectors_3.hpp | 70 | Finite indices, indexing, search and zip |
| unsigned.hpp | 67 | Modular arithmetic, complement, order and cancellation |
| ranks.hpp | 6 | Interval, midpoint and componentwise decreases |
| bounded_indices.hpp | 14 | Comparisons and order of finite indices |
| integer_division.hpp | 115 | Signed quotients, remainders and divisibility |
| integer_identities.hpp | 166 | Integer order, signs, embeddings and absolute values |
| natural_division.hpp | 137 | Natural quotients, divisibility and common factors |
| natural_identities.hpp | 122 | Natural arithmetic, inequalities and truncated subtraction |
| propositional.hpp | 23 | Implication, congruence, equivalence and resolution |

Use the CPPL driver with `-Istdlib/include` in a checkout. Include the
headers you need. [use.cpp.in](use.cpp.in) applies a named law in a written
proof. All declarations erase. Parameter types determine the domain.
Sums and products use finite sequences of partial results with explicit
initial values, lengths and recurrences. Permutations use inverse index
maps, reversal or exchanges. Rank inequalities help establish decreases.
A recursive function still owes its own termination proof.

## Abstract algebra

`<cppl/algebra.hpp>` is written by hand, not rendered. It defines
properties, structures and orders over explicit operations and proves each
of its Laws once for every carrier. Apply a Law at concrete operations by an
ordinary call such as
`group_cancel_left(@Z,lambda(@Z x,@Z y){x+y},@Z(0),lambda(@Z x){@Z(0)-x},a,b,c)`.
The structure premises are then owed at those operations. Each Law requires
only the parts of a structure that its proof uses. `e2e_math_algebra`
checks the header, a client and the refusals. A partial order whose
operations are least upper and greatest lower bounds (`join_of`, `meet_of`)
yields its lattice by `order_lattice`, without a second proof.

`<cppl/collection_algebra.hpp>` is also written by hand. It states the
collection Laws over `size`, `at` and `contains`. Set operations are
specifications by membership (`union_operation(u)` and the like), so the
set lattice `set_lattice(i,u)` and the union monoid `set_union_monoid(u,e)`
hold for every operation that meets them. Both come from the abstract order
Laws at the subset order. A client invokes `order_transitive` at sets and at
sequences alike. `e2e_math_collection_algebra` checks the header, a client
and the refusals.

`<cppl/vector_algebra.hpp>` is also written by hand. A vector is a sized
sequence `@Sized<T,n>`, and an operation on vectors is specified by its
reads: `pointwise(T,n,f,p)`, `pointwise_unary(T,n,g,q)` and
`constant_vector(T,n,e,z)`. Each structure of `<cppl/algebra.hpp>` then
holds of vectors: `pointwise_monoid`, `pointwise_abelian_group`,
`pointwise_ring` and `pointwise_distributive_lattice` take the element
structure and return the vector structure, so integer vectors form a ring
by one call and every abstract ring Law applies to them. A type argument
with a comma inside is written in parentheses in a proof step, as in
`group_cancel_left((@Sized<@Z,n>),p,z,q,a,b,c)`. All headers are formatted
with `cppl-format`. `e2e_math_vector_algebra` checks the header, a client
and the refusals.

`<cppl/multiset_algebra.hpp>` is written by hand too. A multiset is a map
`@Map<@Z,@N>` read through `count`, which is zero at an absent key, so its
Laws hold up to `same_counts`. The sub-multiset order is a preorder of
`<cppl/algebra.hpp>`, and a sum is any operation specified by
`multiset_sum(s)`. `e2e_math_multiset_algebra` checks the header, a client
and the refusals.

`<cppl/sequence_algebra.hpp>` states Laws of the sequence constructions
`concat`, `update`, `reverse` and `transform` for every element type: their
sizes, the reads of `update` and `transform`, `update` twice and at its own
read, `reverse_involutive`, and `transform` over the other three. The
compiler expands each construction into its observations, so a Law is a
statement about sizes, reads and equality. `e2e_math_sequence_algebra`
checks the header, a client and the refusals.

`<cppl/matrix_algebra.hpp>` reads a matrix as a vector of rows,
`@Sized<@Sized<T,m>,n>`. `matrix_abelian_group`, `matrix_commutative_monoid`
and `matrix_ring` invoke the vector Laws at the elements for the rows and
again at the rows for the matrix. `e2e_math_matrix_algebra` checks the
header, a client and the refusals.

`<cppl/set_algebra.hpp>` states Laws of the set constructions `set_union`,
`set_intersection`, `set_difference`, `insert`, `erase` and `filter` for
every element type: membership of each, the lattice equations of union and
intersection, differences of a union, and `insert`, `erase` and `filter` over
the others. `<cppl/map_algebra.hpp>` states Laws of `put`, `erase` and `keys`
for maps of counts over every key type. Such a map observes its keys only
under an equality decision, so each map Law takes `d` with
`equality_decision(K, d)`; integer keys pass
`lambda(@Z p, @Z q){decide(p == q)}`. `e2e_math_set_algebra` and
`e2e_math_map_algebra` check the headers, clients and the refusals.

`<cppl/rational.hpp>` defines the rational numbers. `Rational` is a quotient of
pairs, and `rational_fraction(n, d)` is `n / (d + 1)`, so no denominator is
zero. The `ratio_*` Laws are the arithmetic of integers and pairs behind the
`rational_*` Laws, which state a dense Archimedean ordered field that contains
the integers. Division has no operation, because an integer term cannot be
converted to `@N` in a typed Law; `rational_division_exists` gives the
quotient by a value other than zero and `rational_product_cancel` shows that it
is the only one. `e2e_math_rational` checks the header, a client and the
refusals.

## Offline verification

[Retired names](retired.tsv) map duplicate declarations to their retained
laws. A dash marks an identity that reduced to a choice between identical
values. When using a replacement, match arguments by their mathematical
roles. Their order can differ.

The [import queue](backlog/README.md) records failed translations and
proof attempts by reason. It also distinguishes aliases and candidates
that passed replay but still need review.

From the repository root with the dev driver and standalone checker built,
run either command.

```sh
ctest --test-dir build/dev -R '^e2e_math_library$' --output-on-failure
bash tests/support/bounded.sh bash tools/math/check.sh
```

Set `CPPL_MATH_JOBS=4` to check the combined client and up to three headers concurrently.
Each worker still checks both runs of the same header.

The second command retains the displayed scratch directory. Replay any
`*.hpp.first.ev` file with `build/dev/bin/cppl-recheck`. The test compiles
all headers together and checks the trust report and empty projection.
The combined evidence exceeds the kernel's
document form limit, so the script emits a separate proof file per header.
It replays every file with the kernel alone, matches each obligation name
and checks both complete passes against the library manifest. Each file
must match byte for byte on the same toolchain. A separate consumer
exercises an explicit application.
Controls cover a missing dependency, a dependency cycle, an altered instance,
a false claim, edited evidence, a renamed duplicate, a trusted declaration
and incorrect signed division or lattice instances.

[Batch expansion](IMPORT.md) describes the optional extraction and translation
tools, the declaration format and the scope of the upstream comparison.
[Third-party notices](../../stdlib/include/cppl/math/NOTICE.md) accompany
the installed headers.
