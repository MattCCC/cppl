# Interpreting indexed sequences

`run.sh INPUT.ir OUTPUT_DIR` uses the same pinned D1 authentication and
[verification process](../multiset/SEMANTICS.md) as the multiset decoder.
Sequence parameters for vectors have a length constraint. A Fin parameter
has an explicit strict upper bound. An indexed function over Fin uses a
sequence with that exact length. A cast changes the length expression
under the equality carried by the source term.

Pointwise read expressions preserve the order of appends, edits, casts
and projections. Products use two equal-length sequences. A membership
witness for a pair has a single position shared by both projections.
Rectangular vectors constrain every row width. Flattening divides by the
width for the row and uses the remainder for the column. Width zero has
no valid output position. Both arithmetic expressions remain total there.

Polymorphic value parameters specialize to mathematical integers.
Universal predicates use finite sets. Unary functions use finite overrides
of identity. Binary functions use nested maps and return the second argument
on a miss. A partial function returns none on a miss. A block function
returns a fixed-width row, repeating its argument on a miss. These are
specializations of the source parameters. Nested existential functions
cannot be restricted to those representations.

First-match searches constrain a witness at or below the length, require
a hit below that length and exclude every earlier position. Reverse search
uses the reversed domain. Replacement changes only the first matching
position. Only recognized decision instances or lawful Boolean equality
permit using mathematical equality. A plain BEq parameter specializes to
a separate binary relation per instance. It may be asymmetric. The needle
is the left operand in contains and the right operand in count, finIdxOf?
and vector replacement. Summing counts over a rectangle uses one prefix
per row and a separate prefix for the row totals.
Folds expose the initial value and
every step. A right fold traverses from the end with arguments swapped.
A subtype input retains its predicate at every position. Projecting
proofs away relies on the checked typed term and proof irrelevance.

The arithmetic instances act pointwise on mathematical integers.
Vector multiplication and multiplication by a scalar have separate
instance checks. The sum of a sequence uses a prefix sequence initialized
at zero. A binary Boolean relation is a map to finite sets. At a missing
key the relation is false. Decisions over bounded indices or membership
are translated only for recognized decision procedures.

Sequence Boolean equality compares the two lengths and then tests
corresponding positions. A partial equivalence instance adds symmetry
and transitivity, with no reflexivity assumption. A reflexive instance
includes the diagonal. Boolean lexicographic comparison requires an
in-bounds witness, Boolean equality on its prefix and the user relation
at the witness. Array comparisons require explicit matching sizes.

Function equality quantifies the argument in its own scope, including
the vector length guard. An `Option.get` payload requires an exact
presence fact in the premises. Matching on an attached element binds
its value and proof separately. A `Fin` range stores the zero-based
index and keeps the bound from the vector type. Only concrete `Id`
folds and indexing operations eliminate their identity wrappers.

See `Bridges.lean`, `Higher.lean` and `Comparison.lean` for the correspondence checks.
The Lean proofs do not check the implementation of the decoder. Every
generated declaration needs independent C++L evidence.
