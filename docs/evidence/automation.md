# Automation and diagnostics

[Implementation status](../STATUS.md#automation-status)

## Witnesses and induction

Automation must not weaken the meaning of `PROVEN`. A Law ending in
`;` can be closed by checked automation (PROOF-002). The current grammar
has no separate `proof auto` statement.

Witness search in `compiler/automation/src/witnesses.cpp` can combine
linked equations, repeated sums, integer conversions and a quotient
and remainder of the same dividend. It drops an intervening binder
only after checking independence. These steps propose candidates.
The kernel checks the original instance with all membership and
definedness conditions. `e2e_existential` combines this search with
sequence lengths, induction over a set prefix and a function invariant.
A loop with a quantified invariant passes the result of a recursive
function to another call at the same dependent signature. The caller
compares the final reference value with its entry snapshot. The negative
case checks that a witness about the loop head cannot replace that snapshot.

Automatic induction searches unsigned and `@N` goals under universal
binders, conjunctions, either side of a disjunction, instantiated
existential bodies and conclusions of implications (INDUCT-001,
INDUCT-005, PROOFSRC-004). The search is bounded.
The kernel checks the chosen alternative, including the base and step.
Failure to find evidence leaves the goal unresolved. `unit_arithmetic_test`
replays candidates against the original and weakened premises.
`e2e_induction`, `negative_induction` and `kernel_induction_test` cover
the two domains, nested alternatives, missing cases and invalid guards.

Proof certificates and independent checking cover the current kernel
proof terms, including arithmetic certificates. Every successful strategy
submits its candidate to the kernel. A separate process can replay the
canonical document without automation or a compiler frontend. The checks
include the bounds, statement and assumption handling described under
[Proof system status](../STATUS.md#proof-system-status). Source completeness and
authenticity are outside this verdict (TCB-RECHECK-004).

## Equality and arithmetic search

The definitional strategy proposes reflexivity after kernel normalization.
Simplification uses the same normal forms and rewrites with proven
equalities. If rewriting in the supplied order fails, a second pass can
expand a variable introduced on either side of an equation. Each reversal
has its own symmetry proof, followed by equality elimination for the
substitution. Both passes share the expansion budget. No new equality
or trust rule is needed (EQ-002 to EQ-007, PROOF-002, TCB-PRODUCER-001).
`unit_arithmetic_test` varies the orientation of all three equations and
the order of projections onto structured values. `e2e_rewritten_proof`
covers wraparound, scoped variables, rejected cycles and native execution.
These strategies run during proof search and add no surface syntax.

Arithmetic automation proposes evidence for contracts and Laws. Linear
steps use Fourier-Motzkin certificates checked against constraints the
kernel states. Products, quotients, modular equalities, shifts and bitwise
bounds combine those steps with ordinary kernel proofs. For example, the
search compares two unsigned quotients with the same positive divisor
when their dividends are positive constants at most half the unsigned
maximum. It splits the divisor into intervals and uses quotient
reconstruction and product order to exclude the reversed strict inequality.
The search is bounded. An exhausted budget leaves the obligation unresolved
unless another checked proof succeeds. No external solver is trusted.

Contradiction solving uses the same checked arithmetic and logical
evidence. The search for a written contradiction is always about
`False` under the current premises. An omitted case contributes its
discriminator and a runtime claim contributes the facts of its path.
Automation cannot replace the named evidence or discharge either claim
by proving the surrounding goal (CASE-012 to CASE-016, VERIFIED-045).

The elimination substitutes each equality a system states for one of its
unknowns before it combines every row that bounds an unknown from above with
every row that bounds it from below. Combining every pair multiplies the rows
at each step, and three equalities among four bounded unknowns already passed
the search's bound on rows that way, so a claim that followed from them stayed
unresolved; a substitution is the same projection and leaves no more rows than
it was given. Where a substitution would leave the core's integers, or the rows
still outgrow the bound, every pair is combined as before. The search stays
untrusted and the kernel checks each certificate it finds; there is no kernel
change (`e2e_linear_equalities`, `negative_linear_equalities`,
`unit_refutation_test`). This moved the verification semantics, at 1.2.0, to
`cppl-verification-13`.

A comparison of two machine integers wraps their difference, so a premise that
two differ is a disjunction over that wrap, and the search splits disjunctions
in the order the system states them, reaching the wraps last: one such premise
per `switch` label the path does not take passed its bound on nodes. Where the
search refutes nothing, it searches again pinning first each wrap that the rows
naming it alone, and each row's bound given theirs, leave a single integer; the
rows refute every other value, so a pin adds no case. A system refuted before
is refuted exactly as before, and the kernel checks each certificate
(`unit_refutation_test`, `e2e_settled_refutation`;
`compiler/refutation/src/refute.cpp`).

The search also rounds over the integers
(`compiler/refutation/src/integer_rounding.cpp`). A row whose unknowns'
coefficients share a factor `g >= 2` that its constant does not, `g·f + c <=
0`, bounds `f` by `floor(-c / g)` over the integers, which the rationals do not
say; rows are first derived by substituting each equality for an unknown of
coefficient 1, which is exact over the integers. Where such bounds refute the
standing constraints, each is taken as an `IntegerSplit` whose other case
contradicts the row it rounds, so a remainder by 4 of a multiple of 400 is 0
and a nonzero multiple of ten divided by ten is not 0. A search makes a bounded
number of these passes. Automation establishes the premise of an implication
in scope without case analyses on comparisons, and leaves them to the case
split on that premise's comparison around the goal: a loop invariant guarded
by where the loop stands, `(i == first ==> v == 0) && (i > first ==> 0 <= v <=
cap)`, is then used, where proving each guard alone had spent the analyses the
split needed. No kernel change (`e2e_integer_divisibility`,
`negative_integer_divisibility`, `unit_refutation_test`).
Of the implications in scope, automation takes first those whose premise
arithmetic settles as the path stands, so a loop invariant or postcondition
stating one case per step count under a guard reaches its own case before the
bound on implied premises is spent on the others. Before a goal is split into
its conjuncts, a fact reached through four or more eliminations is supposed
once as a premise by a cut the kernel checks, and arithmetic tries first the
facts connected to the goal by a variable or a member, so each case's evidence
cites its facts by hypothesis (`e2e_guarded_cases`, `negative_guarded_cases`).
A table of implications premised on the values of one term is also taken
where the goal bounds the term rather than mentioning what a case concludes,
so a count bounded only by its last case, whose conclusion contradicts the
path, is kept within its cases; and where the cases are the conclusion of an
implication whose premise is in scope as stated, `m != 0 ==> (cases)`, that
conclusion is supposed and taken apart first (`e2e_trailing_zeros`,
`negative_trailing_zeros`).

## SMT-assisted integer reasoning

The `smt-integer` fallback decides Boolean combinations of integer
constraints by bounded DPLL(T) search. It works on the typed core after
the prover introduces universal binders and premises. A comparison in
an implication guard can supply a decision even when its operands are
both unknown. Conjunction and disjunction in a guard retain their
logical meaning. An asserted disjunction requires a proof from each
alternative. A proved guard makes the consequent available by implication
elimination. Every branch must establish the goal or derive falsity.

The theory solver uses [linear certificates](../KERNEL.md#12-linear-arithmetic)
over the original machine widths and signedness or the mathematical
integer domain. The compiler still checks definedness separately.
An inconclusive arithmetic query supplies no fact. The search uses at
most 1,024 input nodes, 128 visits to a branch, 48 nested levels and
512 theory queries per goal, with separate evidence and kernel budgets.
Unsupported or exhausted searches may leave a true claim unresolved.
This strategy requires no external solver or solver-specific proof format.

`unit_smt_test` tests transitivity across six guarded comparisons,
wraparound, swapped cases, missing premises, resource limits and a stale
cached proof. `e2e_smt` checks two Laws and a return at a nested indexed
refinement in C++17, C++20 and C++23. It compares cold and warm evidence,
replays it with `cppl-recheck`, runs the erased program and requires
counterexamples for each invalid variant (EQ-009, EQ-010, REFINEOBL-004).

## Products and quotients

Bounded products of unknowns are `IMPLEMENTED` (ARITH-003, ARITH-006). The linear
translation reads `x * y` as a value of its type unrelated to `x` and `y`
(`KERNEL.md` 12), so automation proves lemmas relating them and the kernel
checks each lemma when it is built and every use of it
(`compiler/automation/src/nonlinear.cpp`, `nonlinear_lemmas.cpp`): monotonicity
of a product over a bounded range, by unsigned induction on the factor; from it
the bounds of a product of two ranges and the four McCormick inequalities, the
bounds of a square by a split on its sign, and the order of two products with a
common factor of known sign. For a nonpositive common factor, automation
reverses the order by negating both factors in each product. It requires the
negated ranges to fit and the kernel checks the resulting lemma. A signed
product's representability is
rewritten, by equalities proven from the operands' ranges, to the product of
the operands converted through the narrowest types holding those ranges, which
the kernel's representability rule decides. Each range is guessed by bound
propagation over the facts and kept only where a linear step proves it. Bounded:
products of at most four factors, six products and four orderings per goal,
factors bounded by constants at machine types, and lemmas whose every product
fits the type. Where the rounded ranges are too wide, as for two `int` factors
within `[-46340, 46340]`, cases on the sign of each factor bound the product by
the corners of its ranges (`e2e_nonlinear_arithmetic`,
`negative_nonlinear_arithmetic`, `unit_nonlinear_arithmetic_test`). This moved the verification semantics to
`cppl-verification-12`.

Bounds through a quotient by an unknown divisor are `IMPLEMENTED`, on the
kernel's rule 19 (RFC 0033, `KERNEL.md` 11). The ten rows proved in
`formal/rocq/IntFacts.v` include product bounds for signed and unsigned
machine integers. The product of a quotient and its divisor fits unless
the signed dividend is the least value and the divisor is -1. A factor
between zero and another keeps a product within the type. The quotient
moves toward zero as a positive divisor grows, including at `@Z` and `@N`.
A separate attempt reconstructs the dividend from the quotient and
remainder using wrapping operations. Source operations still owe their
own definedness checks (`e2e_unsigned_quotients`, `negative_unsigned_quotients`).
`compiler/automation/src/quotients.cpp` instantiates them at the quotients a
goal and its facts mention, each premise a linear step: a product guarded by
`a <= INT64_MAX / b`, `b < INT64_MIN / a` or their mirror images in each sign
case is shown within `int64`, as are a quotient times a factor between zero and
its divisor, and `x / d + 1` and `x / d - 1` where `d >= 2`, by cases on the
sign of `x` where it is unknown. Two quotients of one dividend by unknown
divisors of known order are ordered by the dividend's sign. The search also
uses positive literal divisors that occur only in the conclusion. For example,
`d >= 7u` establishes `x / d <= x / 5u` for unsigned operands. The
`ordered_arithmetic.cpp` fixtures check both orderings, including false
claims with weaker sign or divisor premises (ARITH-007).
`compiler/automation/src/tables.cpp` takes cases
on `x <= c` for each value `c` a table of implications in scope, `(x == c) ==>
P`, is premised on, such as a loop invariant stating `power` for each step,
using each implication where a linear step proves its premise; tables of 2 to
32 values, 32 analyses a proof search, each begun only for a goal that
mentions what the table's conclusions mention. Before its cases, an analysis
supposes each side of every conjunction in scope on its own, and arithmetic
cites a fact by such a hypothesis rather than through the conjunctions above
it, which keeps the evidence of a 19-row table at about 6 MB rather than past
what `cppl-recheck` reads. A use of an implication whose premise is not proven
gives back the case and selection splits it spent. The search considers
at most six quotients per goal. Where no table of values is in scope, one whose
premises compare a term with literals in any way, `(x < 10 ==> r == 1) && (x >=
10 && x < 20 ==> r == 2) && (x >= 20 ==> r == 3)`, is taken cases on at the
values where they change. Implications whose premises `&&` and `||` connect, as
`lo <= x && x < hi ==> r == 1` with `lo` and `hi` unknown, are used by deciding
each part, at most four parts an analysis and eight analyses a proof search
(`e2e_ranged_cases`, `negative_ranged_cases`, `unit_table_cases_test`;
`e2e_quotient_bounds`, `negative_quotient_bounds`, `kernel_int_facts_test`).
This leaves the verification semantics at `cppl-verification-13`.

## Bitwise bounds

Bounds of `&`, `|` and `^` of two unknowns are `PROTOTYPE` too, with no kernel
change. The core states `x & y` as the sum of `2^i` times the product of the
two operands' bits `i`, which the linear translation reads as unknowns
unrelated to `x` and `y`. The automation builds closed lemmas, `forall a b`,
for the unsigned type and the bound on its set bits. Each thread keeps
up to four lemmas. Two comparisons of the same expression can share
one lemma in a conjunction. The kernel checks each lemma when it is
built and again inside every proof that uses it
(`compiler/automation/src/bit_bounds.cpp`). It rests on an invariant of a block
of bit positions: the sum of the products is at most the sum of each operand's
bits, and those sums are within the block's capacity. That invariant holds of
one position by the McCormick inequalities of two bits, and of two adjacent
blocks merged as the core sums them, each block's sum of an operand's bits
stated by quotients of the operand, so that the kernel reads two blocks joined
as the same polynomial as the block they make. Each lemma used at many
positions, and each conjunction a lemma's steps draw on, is supposed once by a
cut, and a goal supposes the lemma and the path's facts once each, so that no
evidence is copied into every step that uses it. A
claim about a shift by an unknown count takes cases on the count from the root
of its selection, under `kMaxCountSplits`, apart from `kMaxCaseSplits`
(`compiler/automation/src/selections.cpp`). A goal that concludes with a
selection and that this search leaves unproven is searched again taking first,
outermost first, each selection whose condition holds none and one of whose
cases linear arithmetic over the premises refutes, keeping the other, so that a
premise deciding an outer bound is not reached only after every choice nested
inside it has been split; where none is decided, the outermost selection is
taken cases on whole. Its refutations and splits are bounded by
`kMaxDecisions`, and a goal proven before is proven exactly as before
(`compiler/automation/src/decided_cases.cpp`). That pass also tries only an
implication in scope concluding that two terms the goal names are equal, as a
callee's `a == 1 || a == 4 ==> result == 50` where the goal relates the result
to 50, so that none is tried in proving an implication's premise about `a` and
the attempts on implications stay within their bound, and takes a disjunction of distinct values of one machine term apart by
cases on each value in turn, in either association: `(a == 1 || a == 4) || a ==
7` is proven as `a == 1 || (a == 4 || a == 7)` and the goal from it by
disjunction elimination, each side tried by arithmetic alone before its case,
so that the search is linear in the sides
(`compiler/automation/src/disjunctions.cpp`, `e2e_called_implications`).

## Counterexamples

Counterexample extraction implements bounded search (CEX-001, CEX-002).
For a failed obligation with at most 32 integer and floating variables,
the search tries for each the
values 0, 1, 2, -1, -2, the type's minimum and maximum and their neighbours, and
every literal of the goal and its neighbours, at most 50,000 combinations. Where
none refutes the goal, and for every other goal, it searches through what the
premises and the conclusion read: a variable, a member of an object or an
element of an array is given a value only where one of them needs it. An
equation gives its own value, two objects supposed equal are read as one, a
premise that fails ends the choice, and the values tried first are those the
refuter's integer assignment gives the linear premises together with the
negation of the conclusion, which is how premises that meet only away from every
edge are met. A nested quantifier over integers is evaluated at every value its
own premises leave where those are at most 64. Otherwise it is evaluated at a few
values and at one value of each region between the points its body compares with, at
most 64 points, where the body cannot differ inside a region; where regions do not cover
the range, the values tried may refute a universal or show an existential and nothing else.
A sequence, a set or a map is given a size and the few keys the goal reads, as in
`size(s) = 1, at(s, 0) = 0`, and the report adds `where no set or map holds another key`.
Every operation
is evaluated with the kernel's normalization, three-valued, and values are
reported only where each premise is true and the conclusion definitely false:
`counterexample: the goal is false when x = 2147483647, y = 1`
(`compiler/automation/src/counterexample.cpp`, `model.cpp`). Each value is named
as the source names it: a parameter, a member (`l.high`), what a call returned
(`counted(limit)`), or a variable a loop changes, as it is at the loop's head
(`i at line 9`). A value the compiler has no name for is `binder` and its number
(`e2e_counterexamples`, `negative_counterexamples`). It is a diagnostic
and never evidence, and it changes no verdict (`TRUST.md` §6). The search
can choose records and arrays for quantified variables and use object and
floating keys. It also tries values near an integer square root, a product
limit and the endpoints of a truncating quotient interval. Every candidate
is checked against the original operations, including wraparound
(`unit_counterexample_test`, `negative_counterexamples`). This search is
incomplete. It can miss assignments outside the sampled values or where
the model cannot decide the premises or the conclusion.

For a fact inside a conjunction, each elimination in its proof restates
the conjunction selected at that level. The search and the obligation
generator now build those steps on demand (`compiler/automation/src/scope.cpp`
and `compiler/obligations/src/available.cpp`). The kernel checks the resulting
proof.

## Diagnostics and reported goals

AI output must always be independently verified. Each failed obligation's
diagnostic states its goal, the kernel's reason for rejecting the evidence, the
obligation's content-derived id and its status, and `cppl-lsp` publishes them as
structured LSP diagnostics; the trust report has a JSON form
(`--cppl-emit-trust-report=<file>`, `trust_report.cpp`), and `cppl check`,
`cppl prove` and `cppl explain` print their results as JSON with `--cppl-json`.

A failed obligation also states its goal a second time, as its author would
write it: one note `assuming: ...` for each fact that may be used, and one note
`to prove: ...` for the claim (`compiler/obligations/src/readable.cpp`,
`unit_readable_goal_test`). The exact form the kernel checks stays beside it as
`goal: ...`. A diagnostic lists the last twelve facts and says how many it left
out; `cppl explain` lists them all. The JSON document holds both forms, the source one
as `assumptions` and `to_prove`. CLI JSON and LSP diagnostics also carry
the full obligation digest, subject, origin, typed binders and offered
trusted laws. This includes a written proof the kernel rejects during
lowering. A failure before a goal exists has only the applicable
diagnostic fields. `negative_counterexamples`, `negative_diagnostic_categories`,
`unit_counterexample_test` and `lsp_background_test` check these records.

Counterexample feedback distinguishes `found`, `none_found` and `not_run`.
A counterexample the search finds appears as a `counterexample: ...` note on the
failed obligation's diagnostic, a line of `cppl explain` and of editor hover,
and in JSON a list that gives each variable's name, type and value. The
model records when no set or map can hold additional keys. All three
search outcomes preserve the kernel verdict. The nonlinear cases in
`negative_counterexamples` check five failures and their values in one
unit, including an overflow in the body of a verified function.
