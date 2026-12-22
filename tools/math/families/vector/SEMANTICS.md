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

Insertion and erasure through the bang operations require the original
index premise. Swapping conditionally checks both indices and preserves
the entire vector if either is out of bounds. A full-range filter can be
observed by quantifying over the surviving input positions. The decoder
checks the exact range of both operations before doing this. A failed
optional map has no payload and leaves a fold accumulator unchanged.
Left and right folds keep their own argument and traversal orders.
Indexed composition keeps the source index in both functions. On the
right of an append the second function receives the shifted index.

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

For monadic searches, `allM` and `anyM`, a quantified monad parameter
specializes to the lawful Lean `Option` instance. An explicit failure set
is separate from a Boolean predicate or partial result map. Traversal
stops on the first failure or decisive answer, with the reverse index
used only when the traversal index is strictly below the length. A
successful miss and a failed search have distinct outer presence flags.
Payload comparison requires success on both sides and two hits. The
specialization makes no claim about other monads or effectful callbacks
outside the represented domain.

The same `Option` specialization applies to monadic folds. A nested
finite map supplies a partial binary transition. A state map records the
accumulator after each prefix. A missing transition or a missing prior
state makes the next state absent. A bind starts its continuation with
the preceding result, including failure. Right folds process indices
in descending order with the element as the first argument. The range
guard precedes index subtraction. Attached elements retain the premise
that every member satisfies the predicate. The prefix proofs in
`Effects.lean` cover both possible initial states.

The input bound of a `Fin` variable is checked before computing
`succ`, `castSucc` or `rev`. The last index of a vector of length
`n + 1` is `n`. Shrinking takes a prefix of length `min i n`.
Padding inserts exactly `i - n` copies with truncated subtraction.
An empty array with reserved capacity has logical length zero.

The checked `swapAt` requires the index bound and returns the original
element paired with the updated vector. Lean's logical `swapAt!` returns
the replacement paired with the unchanged vector outside the bound.
`set!` likewise leaves the logical vector unchanged there. These facts
describe the pinned logical definitions only. They give no guarantee
about executing an out-of-bounds operation at runtime.

Prefix comparison checks the length bound and calls the supplied
Boolean comparator with the prefix element first. The predicate in
`DecidablePred` must match the predicate applied at the same element.
Its finite set representation supplies truth values for both membership
quantification and the corresponding `any` or `all` traversal.

For comparison returning `Ordering`, the result codes for `eq`, `lt`
and `gt` are 0, 1 and 2. A finite table with default `eq` specializes
the comparator. Every lookup is constrained to that range. On equal
lengths, comparison uses the first nonzero result, defaulting to zero
when no index differs. A `Std.ReflCmp` or `Std.ReflOrd` instance adds
the diagonal condition explicitly. A bare `Ord` supplies only a comparator.

An array obtained by projecting equal-width vector rows retains the
common width. The decoder only flattens such projections or the arrays
returned by a fixed-width vector function. It uses row-major indexing
within the product of the dimensions. Width zero gives an empty range.

See `Bridges.lean`, `Higher.lean`, `Comparison.lean` and `Effects.lean`
for the correspondence checks.
The Lean proofs do not check the implementation of the decoder. Every
generated declaration needs independent CPPL evidence.
