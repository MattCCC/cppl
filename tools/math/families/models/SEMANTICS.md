# Collection models for the general Lean importer

The importer uses the pinned D1 application tree, its ordered binder roles,
symbol signatures and nested product classifications. The original D1 range,
universe list, binder positions, dependencies and result stage stay in the
[general scan](../../ports/general.sh). Keep those files with every exported
Law. SCHEMA-041 through SCHEMA-056 distinguish the source correspondence,
the candidate and the independent target proof.

## Measuring an importer change

Run `bash tools/math/families/models/measure.sh --upstream OUT` in the
repository to verify and count the complete pinned port queue, including
MathComp and the Rocq standard library. The queue is a historical profile.
Measure current Lean changes using two full audited `general.sh scan`
directories and a fresh `render.sh` directory with a copy of the exact
`library.ir` used for that render.

```sh
bash tools/math/families/models/measure.sh BEFORE AFTER RENDER INPUT
bash tools/math/ports/general-replay.sh AFTER BIN REPLAY INPUT/delta.ids
bash tools/math/families/models/measure.sh BEFORE AFTER RENDER REPORT REPLAY
```

Use fresh output paths. Skip replay for an empty delta. The measurement
compares both public views and the typed declarations using the existing
`header.awk` comparison. It reports long rows outside that comparison
separately. `novel.tsv` also excludes matches in the prior native batch.
These are syntactic comparisons only. `novel-replayed.tsv` contains
successful target replays, still subject to correspondence and publication
review. `agent3.tsv` records the affected declaration and diagnostic file.
It follows the changing source line numbers in each replay batch and
checks the whole rejected record against the audited queue. Multiple
errors on one declaration contribute a single reason. The diagnostic
file retains every error. A missing row or a mismatched batch fails
the measurement.
`bundles.tsv` ranks complete dependency sets by affected declarations
per distinct missing symbol, a proxy for cost. `families.tsv` counts
rows confined to a single namespace and all rows touching it. Neither
ranking predicts how many target proofs will succeed.

## Predicate sets

The model observes membership in an arbitrary Lean set at one element.
It follows each nested union, intersection, complement, difference,
singleton or insertion at that same element. It checks the elaborated
operation, dictionary, carrier, level and arity at every step. An empty
set is always false and the universal set is always true, even for an
empty carrier. Equality uses pointwise equivalence. Strict inclusion
requires inclusion and the negation of the reverse inclusion.
The pinned [Lean bridges](../../ports/GeneralModels.lean) check these
observations together with `strictSet` in [Collections.lean](Collections.lean).
Unknown operations or a traversal beyond the node budget leave the
expression for ordinary dependency tracking.

Finiteness has an existential enumeration witness. For a set, membership
must agree in both directions with occurrence at a valid position.
For a whole carrier every element must occur. The empty sequence witnesses
empty support. The position bound and branch evidence guard each read.
Neither order nor repetitions affect occurrence. In particular enumeration
length cannot serve as set cardinality. Infinite means the negation of
the corresponding existence statement. The pinned source bridges
`finiteSet` and `finiteCarrier` retain the dependencies of the Lean
enumeration proof in `bridges.tsv`. They add no C++L inference rules.

Images and ranges quantify over the source carrier with a fresh witness.
Preimages evaluate the checked function at the observed point. Identity
and composition retain all intermediate types. The model for `BijOn`
requires preservation of the specified domain, injectivity on that domain
and a preimage there for each element of the target set. Disjointness
checks the complete projections from the standard set lattice and bounded
order. Distinct witnesses for `Set.Nontrivial` are elements of that set.

## Carrier and function properties

`Nonempty` requires a witness and `IsEmpty` rules out every witness.
`Subsingleton` quantifies over pairs while `Nontrivial` needs a distinct
pair. The decoder uses the exact sort of each symbol. For `Fin n` the
quantified domain retains the original bound and equality compares
values. A zero bound supplies no inhabitant. Function properties retain
their domain, codomain and application order. A restricted inverse
requires the equation on its specified set only. The relation between
the two inverse directions and the full `InvOn` contract is checked by
`bothOn`. No existence claim creates a function or a dictionary.

## Order dictionaries

The original binder slot names its first field. A bare `LE`, `LT`,
`Min` or `Max` contains a single arbitrary binary function. For a
preorder the first field is the non-strict relation and the second is
the strict relation with suffix `Strict`. Both are proposition-valued.
The three premises encode reflexivity, transitivity and the defining
equivalence of strictness. A partial order adds antisymmetry.
The suffixes `Join` and `Meet` identify operations with both bounds and
the least or greatest bound property respectively. The two projections
of a lattice share the same partial order. No decision procedure,
totality or distributivity follows from these fields.
The separate `DistribLattice` dictionary retains the additional
`le_sup_inf` premise in its original direction. Only its checked
`toLattice` projection supplies the inherited fields.

The decoder requires each projection at its original carrier, universe
and instance position. Unknown uses keep the source class dependency.
The constructors and round trips in `Collections.lean` check the exact
fields and premises against the pinned Lean declarations.

Set intervals retain each open or closed endpoint independently. Rays
have one endpoint. Upper and lower bounds quantify over every member,
including the empty set case. Suprema and infima are extremal bounds
and need not be members. A greatest or least element must be a member.
Maximality and minimality require only the reverse comparison against
comparable members. Covers exclude an intermediate strict step.
For monotonicity on a set, both operands must belong to that set.
Antitone functions reverse the comparison only on the codomain.

## Binary relations

A homogeneous `A → A → Prop` parameter binds two ordered arguments
of type `A` and returns a proposition. The second domain is checked
under its own binder. The inverse argument maps are `relationArgs`
and `relationPair`. Partial applications and unobserved higher-order
uses remain unresolved. Order lambdas must apply their own two operands
through a checked projection. A reverse comparison swaps them once.
Mutual relatedness, comparability and incomparability observe both
directions even for a relation with no order properties.

Pairwise conditions, chains and antichains apply only to distinct
members. Directedness keeps the common witness inside the given set
and includes equal inputs. Order connectedness quantifies over each
closed interval with both endpoints in the set. The Lean bridges check
these restrictions and the components of an equivalence separately.

The relation properties in `Std` and the unbundled `IsRefl` through
`IsLinearOrder` classes are propositions. Their constructors retain
the exact proof fields, including inherited conjunctions. Asymmetry
forbids the reverse edge. Antisymmetry permits it when the endpoints
are equal. Trichotomy includes equality, whereas totality requires an
edge. A swap must have a constant propositional result family, and a
pullback by `Function.onFun` applies the same typed map to both endpoints.

## Proposition decisions

An explicit `Decidable p` instance or value binds a Boolean and a checked
equivalence between its truth and the original proposition. The domain
and each observation resolve the proposition at their own binder depth.
`decisionBitBack` and `decisionSourceBack` check both directions of this
representation. A branch on a represented decision checks the exact
result universe and both arm types. A proposition without a matching
decision supplies no Boolean. Decisions below a premise remain unresolved.

## Ordered lists

The order and length of `List A` are carried by `@Seq<T>` at the
element's original level. The positional observation `xs[i]? = some x`
requires the bound and a guarded read. Extensional equality compares
this observation at every natural position and element. This covers
different lengths and repeated values, even at an empty carrier.
Only membership, subset and disjointness use existential positions.

The decoder propagates positions through cons, append, reversal and
map. For append the right position is offset by the exact length of
the left argument. Reversal requires a valid position before subtraction.
Map retains the source item at the same position, including when the map
identifies two items. Each operation has a separate length observation.
Pairwise uses strictly increasing indices. Chains compare immediate
neighbors. Nodup requires unequal elements at strictly increasing indices.
The `listRead` through `listUnique` bridges check these observations.

## Vectors

A vector has type `@Sized<T,(n)>`. Array size and list length of its views
both observe `size`. Equality of two views uses vector equality only for
identical element types and length indices. Transport checks the source
and destination in order against an earlier natural equality. Access
checks the precise dictionary and its bound predicate, or the `Fin`
domain of the index. The original bound and type remain in scope.
The derived named witness `vectorBound` is the same bound at the size of
the represented vector. The Lean bridges `bound` and `finBound` establish
this consequence. The importer introduces it only at the direct goal
with no inner or trailing binders. A proof under a different binder
cannot be moved to that scope.

A read after `Vector.map` checks the same source, destination, length
and function as mapped membership. It reads the original element at
the supplied index and applies the function once. The bridges
`mappedGet` and `mappedIndex` check both index forms. For `Fin.val`,
the supported `Fin.val_lt_of_le` path uses the same finite index and
the reflexive comparison of its own length. The importer validates
the entire proof application. The bridge `finiteRead` checks the
result. Equal bounds in the same scope share a witness. When both
sides then coincide, the general scan excludes the reflexive target.

Membership uses an existential index with a strict bound and a local
`branch` witness for the read. The bound also occurs outside the branch,
so the inactive arm cannot witness membership, including at length zero.
Array and list views retain the same vector and index. For a mapped vector
the importer checks both universe arguments, the full function signature
and the unchanged length before applying the function to the read.
`positionMember`, `arrayMember`, `listMember` and `mappedMember` establish
these observations in Lean. SCHEMA-031 preserves a rigid sequence
element and its level, including for a vector of length zero.

For a comparison with a Boolean literal, `any`, `all` and `contains`
observe precisely the bounded positions. The read and predicate call
share the scope of the positive branch. An empty vector therefore
satisfies every universal test and no existential test. The bridges
`anyPosition`, `allPositions`, `containsPosition` and `testFalse`
check the two polarities. `contains` applies the actual `BEq` field
to the search key first. `beqFields` and `beqSource` preserve an arbitrary
binary Boolean function. `beqReflexive` checks just the reflexive law.
Only a separate `LawfulBEq` premise supplies the reflection proved in
`beqLawful`. A `DecidableEq` dictionary cannot replace a `BEq` field.

## Multisets

A finite map to natural counts represents a multiset. The lookup is
guarded by membership of the key. An absent key has count zero and
a stored zero contributes nothing. Pointwise count equality identifies
these representations. The bridges `encode`, `decode` and `independent`
establish coverage in both directions and independence of list order.

Membership tests positivity. Subset compares membership, while the
multiset order compares counts. Addition sums counts, subtraction
truncates, erasure removes one occurrence, union takes the maximum
and intersection the minimum. The distinct operations have their own
rules. In particular `ndinter` retains the left count for keys on the
right and `ndunion` retains the right count, adding one for a missing
key present on the left. Membership in an image requires a preimage
with positive count. It makes no injectivity assumption. The importer
keeps dependencies on an unresolved operation or an unsupported equality
instance. For a rigid key type the decoder requires an explicit equality
decision on the same carrier at the same level before the first observation.
It checks the entire parameter prefix, so the decision can follow the map
itself. The reflection premise precedes every source premise. Without it the
map retains a dependency on `Multiset`. The cardinality of a multiset
cannot be inferred from the size of a map's domain.

For a predicate `p` on a carrier `T`, the binder `DecidablePred p`
has a Boolean function `d` of type `@Fn<T,bool>` with the exact condition
`holds(d(x)) <==> p(x)` for every `x`. The two conversions and their
inverses are checked in Lean by `bitsValid`, `bitsBack` and
`decisionsBack`. The filter keeps the original count at a key when
that decision is true and gives zero otherwise. The bridge `filterCount`
checks this observation. Both the predicate and its decision must resolve
to the original binder slots, even for nested filters on one carrier.
Passing a decision outside a supported operation preserves a named
dependency on the source definition.

An explicit `DecidableEq T` has type `@Fn<T,T,bool>` in the target.
Its contract relates the result to equality at **every** ordered pair
of arguments. The Lean bridges `eqBitsValid`, `eqBitsBack` and
`eqDecisionsBack` establish both directions. The decoder uses the
decision bound at the source application of `count`, `erase` or
`ndinsert`. For `ite` with natural arms and for `Decidable.decide`,
the predicate, operands and decision must match at the same binder
depth. The bridge `decisionChoice` checks the Boolean guard. An
application with an unmodeled use of the dictionary still depends
on its source definition. A statement without an equality dictionary
acquires no additional binder. The guarded counts allowed by SCHEMA-028
then have only their positive threshold interpretation. Their comparison
does not supply a Boolean equality decision for a map lookup.
The source threshold at a positive natural `k` means that `k` copies
of the key form a submultiset. The bridges `reaches`, `reachesOne`
and `reachesZero` establish this for repetitions, membership and zero.
`thresholdOrder` and `thresholdEquality` prove inclusion and equality
of the thresholds for repetitions without a decision parameter.
`thresholdDecision` checks agreement with an actual count when the
decision is available.

## Commutative monoids

Each source instance binds its own explicit dictionary. The ordered
fields are multiplication, unit and natural power with exponent first.
The six premises record associativity, left and right identity, both
power equations and commutativity. The Lean bridges `valid`,
`fieldsBack` and `sourceBack` check the two directions of this
correspondence. Only the exact projection paths ending in the captured
instance are recognized. An unresolved class remains a dependency.
Under SCHEMA-021 and SCHEMA-023 the structure binds `@Level u` and
`@Type<u> T`. Each application supplies the original level and carrier
in that order. The source universe list determines the ordinal of each
level independently, including for two dictionaries in one Law.

The additive dictionary has its own `add`, `zero` and `nsmul` fields.
The six analogous equations use those fields. A natural scalar stays
first in `nsmul`, whereas the exponent in `a ^ n` moves to the first
argument of `npow`. The two projection chains are disjoint. Lean checks
`addValid`, `addFieldsBack` and `addSourceBack` as well as the three
field observations. An additive action on a multiset still multiplies
counts, independently of any dictionary on its elements.

`dictionaries.sh SCAN OUT` records all represented source instances
and materializes units whose only named dependencies are CommMonoid
or AddCommMonoid. It checks the source universe against its position
in the declaration and requires the exact alias in the instance binder.
The two templates keep their own field order. The materializer compares
the explicit level in every application with its reference and the
level of its carrier binder. Each unit
retains the original candidate line. A ready unit still requires
type checking, proof construction and independent replay.
Run `bash tools/math/families/models/test-dictionaries.sh SCAN OUT`
to check byte preservation and changes to a class, alias, level or
declaration category.

## Validation

Run `bash tools/math/families/models/test.sh INPUT ROLES OUT` in the
repository with the pinned input directory, the directory containing
`lean.roles` from `ports/attach.sh` and a fresh scratch path.
The tests decode both full partitions and mutate edges in memory.
Run `bash /path/to/tools/math/families/models/check.sh` from the compiled
pinned Mathlib checkout with its Lean on PATH. The check compares the
source theorem assumption closures against `bridges.tsv`. These entries
grant no authority to the C++L kernel. Use the existing
[general replay](../../ports/GENERAL-REPLAY.md) for target proofs.

Keep the [Vector](../vector/NOTICES.md), [Multiset](../multiset/NOTICES.md)
and [source notices](../../../../stdlib/include/cppl/math/NOTICE.md)
with the source records and the pinned Mathlib and Lean
[Apache 2.0 license](../../../../stdlib/include/cppl/math/third_party/Apache-2.0.txt).
Preserve the general scan's module notices for declarations outside those
two namespaces.
