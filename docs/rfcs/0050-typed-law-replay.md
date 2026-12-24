# RFC 0050 — Typed Law reduction certificates

## Status

Implementation proposal for 1.2.0, supplementing [0049](0049-parametric-laws.md).
[SPEC §10.7](../SPEC.md#107-mathematical-law-schemas) governs. See the
[acceptance matrix](../evidence/typed-laws.md) for implemented scope.

## Motivation and goals

On 73bca4d50, `respect(@Type A,@Type B,@Fn<A,B> f,A x,A y)` with
`expects(x==y) proves(f(x)==f(y))` and the signature
`respect(@Type A,@Fn<A,A> f,A x,A y)` both replayed as obligation
`7b7190c5f2c46d54`. The two type slots disappeared in general_parameters.
The remaining map had integer keys and values in both compilations.
A binary signature failed at general_value before proof search. A proposition
binder failed the dynamic carrier test. Preserve a typed assertion through
replay, including an explicit edge for an application. No public syntax,
switch, source specialization, C++ representation or runtime change.

## Judgments and static semantics

Use the following certificate interpretation for SCHEMA-001–004 and
SCHEMA-066–069. The names in this section describe checks on a representation.
They introduce no surface language rules.

* In a telescope prefix G, G |- T sort requires every type reference to
  address an earlier universe slot at its declared level. Value, proposition
  and function slots are distinct. A function has an ordered nonempty domain
  and one codomain. A lookup G |- i : T reads the exact binder type.
  G |- f(a...) : B requires a full application of the declared signature
  with each argument judged at its own domain. No equality on functions.
* Positions count from the outside. Extending a prefix leaves earlier
  references fixed. A substitution from G into D is a list of terms in D
  typed at the corresponding G types instantiated by the previous entries.
  Substitution acts simultaneously. Under a binder map the fresh position
  to the fresh position of D, without reinterpreting a substituted slot.
  Conversion compares normalized typed trees, never integer encodings.
  At a rigid type position in a pair or dependent function, infer an
  omitted argument only from a component that is closed over D. Check
  its universe and require every occurrence to give the same type.
  An index local to the signature cannot escape into D. For a lambda
  check each domain and the result after opening earlier parameters
  in order. Compare every component even when inference is vacuous.
  For example, matching `@Pi(@N k,@Sized<A,k> xs){@N}` against
  `@Pi(@N i,@Sized<B,i> ys){@N}` previously left A unresolved.
  Infer B from the elements, keeping i local. Traverse matching
  sequence element and map key positions recursively, including
  beneath a function. These are strict subtrees of checked signatures.
  Reuse the existing slot, level and substitution checks. A later
  occurrence at a different element type or an index referring to a
  different parameter still fails the full signature comparison.
  This derives an existing substitution and changes no core rule.
  At a family application, compare the actual head to the previously
  supplied family reference. For example, `F(@Seq<A>)` against
  `G(@Seq<B>)` with F mapped to G previously failed to determine A.
  Match only corresponding type positions, descending through nested
  applications such as `H(F(A))` as long as each head matches. Use
  the original outer scope for each candidate. In `F(@Sized<A,k>)`
  the element can determine A while the length k stays local. A direct
  candidate for A containing that k would escape and must fail.
  This recursion visits strict subtrees of the original signature.
  Compare the entire specialized result, including every value index,
  even if a type argument was supplied explicitly. A substituted family
  body can discard or duplicate its argument, so do not invert one.
  The rule concerns syntactic substitution and requires no equality
  reflection or injectivity axiom.
* For SCHEMA-005 and SCHEMA-009–011, restrict a value by its finite
  bound, scalar predicate or length equation before the explicit premises.
  At a pair, open the second type with the actual first projection. A
  universally quantified restricted value supplies its domain condition.
  A natural below zero eliminates by absurdity. This supplies no witness.
  Sequence lookup, map lookup and transport must point to a strictly
  earlier named proof of the exact bound, membership or directed index
  equation. Substitute the retained condition along with the observation.
  Transport preserves elements. Lowering a lifted value requires the
  original level pair. No rule reflects sequence equality from length.
* For every valuation of G, interpret a proposition slot by any proposition,
  a sort by a carrier and an operation by any total operation of its type.
  For G |- H entails C, a sufficient obligation can recursively replace a
  **positive** equality of two applications of the identical operation by
  pointwise equality of the argument tuples. Equal arguments give equal
  results by substitution. Identical terms need only the identity proof.
  No injectivity, extensionality, decision or inverse implication follows.
  Preserve premises exactly. Leading universal goals extend the arbitrary
  valuation. Quantified subterms cannot be treated as finitely sampled calls.
* Open a leading existential premise at a fresh position and shift all
  later local binders. The requested goal cannot contain that fresh slot.
  The structural `unpack` edge also descends through premise conjunctions
  under SCHEMA-026 and EXISTS-005. For example, from
  `(exists(T x){p(x)}) && (exists(T y){q(y)})` derive
  `exists(T x,T y){p(x) && q(y)}`. Previously neither witness was
  available. A shared witness for both predicates does not follow.
  Model the block of independent witnesses by a product and a nested
  block depending on an outer witness by a dependent sum. Preserve each
  domain restriction, the conjunction and both subtrees. Shift the
  right subtree over the left witnesses, then the left result over the
  right witnesses. Do not descend through an implication, disjunction,
  equivalence or universal premise. Recheck the lifted conclusion.
  This wrapper takes one direct or earlier application at ordinal zero
  and requires an opening below a conjunction. Use the existing depth,
  slot and substitution limits. The walk visits each eligible node once
  and each shift is bounded by the substitution budget.

  A `branches` wrapper at ordinal zero requires one structural direct
  or earlier application edge. Reconstruct the original goal or the
  specialized prerequisites before splitting. In positive position
  replace a conjunction by two goals, an equivalence by both implications
  and `(P || Q) ==> R` by `P ==> R` and `Q ==> R`. These equivalences
  are preserved below universal and implication conclusions. Copy the
  whole prefix without moving any term across a binder. Do not descend
  through an existential, including one over an empty domain.

  For example, from `forall(T x){p(x) && q(x)}` derive the conjunction
  of both universals. Previously both goals remained opaque. Each leaf
  has independent quantifier opening, premises, guards and token table.
  Conjoin the checked obligations under a common token prefix of the
  maximum required width. A uniform proof holds under every atom
  interpretation, so each conjunct can be interpreted separately.
  This does not equate any source atoms between branches. Limit the
  tree to eight leaves, reject unused wrappers and exhausted work,
  and preserve ordinary structural limits in each leaf.

  A `combined` edge composes these projections. Previously a proof
  could open a witness in a conjunction or specialize at a pair field,
  but could not use both to prove a single nested existential. Its first
  child is the original direct or earlier application. At ordinal 0 keep
  finite domains intact. At ordinal 1 first apply the finite equivalences
  of RFC 0052, including natural unit comparisons, requiring a finite
  quantifier. Split the resulting positive prefix as above. Within each
  leaf open conjunctive witnesses, then collect typed pair projections
  and instances. Remaining children are optional `witness` records in
  strictly increasing zero-based leaf order, left to right. Each contains
  exactly one total call checked as for `supply` in that leaf alone.
  Reject extra, unused or ill-scoped calls. Require at least two distinct
  steps among finite projection, splitting, opening a conjunctive witness,
  using a component and using a supplied call. The same eight-leaf bound
  limits total work to eight bounded reconstructions plus one finite pass.

  Semantically the finite equivalences preserve the whole sequent.
  Splitting reconstructs both sides. Under each universal valuation
  eliminate an existential premise by considering every witness block
  satisfying its guards. The conclusion remains independent of the block.
  For each such valuation use component projection equivalence with the
  interpretation of that leaf's atoms. The checker never searches for
  a witness or uses the result of a sibling proof as a premise.

  Specialize universal hypotheses at available values of the exact type.
  Retain the universal itself together with each consequence. Conversely
  add a disjunct for each sufficient existential introduction, retaining
  the original existential. Natural and integer zero are available at
  their respective types. An abstract domain has no implicit witness.
  A dependent pair in the common context supplies both projections
  under SCHEMA-009. For example, from `p : @Sigma(@N i){F(i)}`
  the previously unresolved `exists(@N i){exists(F(i) x){true}}`
  follows by choosing `fst(p)` then `snd(p)`. Open the second type
  with that exact first projection. A different pair's first projection
  does not suffice. Under a substitution s the projections of p at s
  are those of the substituted pair, with the same substituted fiber.
  Only a leading universal goal or opened existential premise can
  extend the common context during quantifier opening.

  The optional `components` edge wraps one direct or earlier application
  at ordinal zero. Attempt it after ordinary structural replay. Include
  both typed projections of each pair slot in telescope order after
  collected calls. Require at least one component instance at an exact
  domain. Preserve the unreduced quantifier as for call instances.
  Use the existing candidate, depth and expansion limits. Never enumerate
  a carrier or create a pair. This needs no kernel primitive.

  A fully applied, typed operation can supply a value when every free
  reference belongs to the common telescope. Do not select candidates
  from a branch, lambda or match arm. Retain the predicate's actual
  operation or dictionary and field. Substitution along an equality
  path requires the original application and equality of every argument.
  This transports the proposition without inspecting its truth value.
  [RFC 0052](0052-finite-index-domains.md) retains finite indices
  throughout ordinary value positions. Check the full body before
  eliminating a quantifier over the empty finite domain.
  An unmentioned application can also witness a quantifier. For example
  `f : @Pi(@N k){F(k)}` gives `forall(@N i){exists(F(i) y){true}}`
  by choosing f(i). Previously there was no call to collect.
  The `supply` edge at ordinal zero carries a direct or prior application
  edge followed by one complete call tree. Its leaves are references
  to the common context or natural zero. A reference may also be
  projected once by `fst`, `snd`, `value` or `size` where SCHEMA-030
  defines that operation. For example, from `s : @Sigma(@N j){F(j)}`
  and `f : @Pi(@N k,F(k) a){G(k)}`, construct a witness for
  `exists(G(fst(s)) y){true}` by applying f to both projections of s.
  Previously no term of the required fiber was available. Reconstruct
  the receiver type at its original slot, then the second type at that
  exact first projection. Projection commutes with substitution of
  the receiver. Preserve subtype conditions, finite bounds and length
  equations. Reading an element still needs separate evidence. Limit
  the additional search to a bounded pass over the common telescope,
  retaining the same limit on supplied calls.
  A `member` or `invoke` may occur as the root of a supplied term
  or as an argument. For instance, a dictionary containing a seed of
  type A and an operation from A to B suffices for `exists(B b){true}`
  even when neither field occurs in the proposition. Previously there
  was no candidate. Use the dictionary slot and the exact field ordinal,
  specialize its signature in order under RFC 0051, and retain every
  argument of an invocation. A member has no argument list. A value
  must inhabit the requested ordinary domain. A function without a
  complete argument list cannot supply an element of its result type.
  Under substitution the selected field is evaluated at the substituted
  dictionary. No equation between different dictionaries is implied.
  Check all arities, argument
  types and the ordinary result after opening each dependent domain
  in order. Admit neither partial operations nor proof terms in this tree.
  Retain the original quantifier, require a matching instance and check
  the property as for collected applications. No search runs in replay.
  The producer may propose compositions using earlier results. Limit
  synthesis by term size, work and number of trials. Failure supplies
  no inhabitant. All certificate limits and prior proof identities remain.
  When more than one index is available, a producer can match local
  parameters in the result pattern against the requested domain. For
  example, with n and m in scope and a call returning F(k), choosing
  n unconditionally misses the witness for F(m). Match a later domain
  such as G(k) against an available G(m) when the result does not
  determine k. Repeated local occurrences must agree. Discard partial
  matches, including bindings from a failed sibling. This is a bounded
  second attempt with the same certificate and replay judgment.
  When x and y both have type A, the first available call f(x) can
  have the correct type B without establishing Q(f(x)). With P(y)
  and a universal premise P(z) implies Q(f(z)), the call f(y) can
  witness an existential over Q. Previously only the first call was
  proposed. Keep the existing first choices, then try distinct tuples
  within the eight-proposal limit. Select one argument at a time
  from the available typed values. The next domain uses the actuals
  already selected. Never allocate a Cartesian product. A completed
  call can be used as an input of another operation, within the same
  work and depth budgets. Evidence contains only the successful term.
  This changes no rule for accepting a certificate.
  The caller checks the resulting formula and the ordinary kernel checks
  the actual choices in the proof. A failed search establishes nothing.
* A helper table contains the reachable declarations in dependency order.
  Check each body over the full telescope before publishing its ordinal.
  Each call supplies every formal, including unused parameters. Recheck
  the result type after simultaneous substitution. Check the guard and
  both value arms of a choice before selecting a constant arm. The body
  and every arm enter the identity even when conversion discards them.
  Missing, cyclic or unreferenced entries invalidate the certificate.
* For SCHEMA-007 and SCHEMA-032, retain the nominal identifier and the
  ordered constructor signatures. An enumeration ranges over the finite
  type of its indices. The only recursive signature is a nullary base
  followed by a unary self successor. Check every arm against its own
  constructor and type the result outside the branch scope. Reduce a
  constructor match by its ordinal, substituting the predecessor only
  for the fresh field. A complete case split rebuilding every constructor
  returns the scrutinee. Disjointness and successor injectivity hold in
  both polarities. These eliminations give no induction hypothesis.
  The optional structural certificate `cases 0` reconstructs a conjunction
  from the declaration alone. After quantifier opening, split the free
  data slots occurring in the sequent in telescope order. Each branch
  substitutes a constructor in the entire implication, including its
  premises. A unary branch uses the slot for the arbitrary predecessor.
  Require the remaining domains to be independent of that slot. Check
  all arms, including the base, within one expansion budget. A producer
  cannot supply an arm list, a field witness or a predecessor hypothesis.
  INDUCT-001–005 keep the existing checked natural and unsigned motives.
* SCHEMA-012, SCHEMA-036 and SCHEMA-039–040 use a separate, concrete
  sequent. Rebuild the three universally quantified goals for R in
  order over one scalar carrier. A quotient binder refers to those
  three exact earlier proofs. A lift declaration refers to that group
  and gives its result type and representative body. Reconstruct the
  independence sequent from R and both substitutions into the body.
  At a use, require that exact earlier declaration, substitute the
  representative and interpret quotient equality through R. No term
  can otherwise inspect a representative. Every natural ranges over
  nonnegative mathematical integers. This construction emits a concrete
  core proposition without abstract tokens. Check an ordinary core proof
  of that proposition and every prerequisite before releasing any result.
  The concrete variant cannot accept a structural theorem or its tokens.
* For SCHEMA-027–028 and SCHEMA-037–038, distinguish decisions from
  propositions and require a checked Boolean at `holds`. Rebuild total
  models only at the declared scalar domains. Use the zero-divisor rule
  before the nonzero case. A negative truncating remainder adds the
  absolute divisor and subtracts its sign from the quotient. Count the
  expanded terms, including repeated subtrees, against the work limit.
  Partial operations in concrete C++L retain the usual definedness checks.
* A concrete theorem may request a `residue` edge for SCHEMA-037–038.
  Check both complete expressions and the original premises first.
  Require identical outer syntax except at occurrences of the same
  pair of Euclidean remainders with exactly the same divisor. To prove
  equality there it suffices to prove that the difference of the
  dividends is a multiple of that divisor. At zero this means equality.
  Inside that relation only, replace the divisor by zero or a Euclidean
  remainder at that divisor by its dividend. Preserve addition,
  subtraction and multiplication. A choice can contribute a common
  residue only if both arms have it. Never apply this rewrite to the
  test, to a truncating remainder or across a change of divisor.
  Discharge the resulting equation by ordinary checked scalar evidence.
  An earlier equality may supply the equation when its two sides
  normalize to the respective residues under the common arithmetic
  context. In that case require the original equality itself. Neither
  cancellation nor an inference from congruence to integer equality
  is allowed. Reconstruct the reduction independently at replay.
* A `branch` witness has its own ordinal space. Resolve its guard
  before introducing the witness. Resolve the first arm under the
  guard and the second under its negation. Pop the binding before
  continuing. Only after resolving observations may the reader treat
  the branch as a choice. Membership can guard a branch but cannot
  enter a scalar decision. `holds(decide(P))` reduces to P only after
  checking P in the restricted decidable fragment.
* For SCHEMA-068 a numeric sequent can instead quantify arbitrary scalar
  observations. Check the original telescope, terms and witnesses first.
  At a source valuation assign each slot exactly the value of its typed
  term. Reuse an ordinal only for the identical term. Generate congruence
  implications for scalar arguments of the same operation, from the inner
  calls outwards. These hold by substitution at every source valuation.
  Other values, including observations of abstract inputs, need no
  numeric encoding of their arguments. A choice can be observed as a
  whole, so an observation conditional on a local proof need never be
  evaluated unconditionally. No decision for arbitrary propositions is
  introduced. The resulting stronger core obligation may fail to prove
  a true statement. Its proof must hold for all assignments satisfying
  the reconstructed guards. Limit both observations and pair comparisons.
* For EXISTS-001–004 and SCHEMA-010,026,068, a numeric certificate
  for a leading natural existential keeps the original quantified body.
  The core target is an existential over mathematical integers with
  the conjunction of a zero lower bound and the scalar property. An
  explicit strict upper bound remains in that property. Only the
  fresh natural becomes the new variable. Outer observations shift by
  one and cannot depend on the witness. Refuse opaque calls on the
  index and unsupported nested binders. Every natural embeds as a
  nonnegative integer. Conversely the lower bound justifies exact
  conversion of the witness to a natural.
  Rule 16 checks the chosen term against its own substitution in this
  body. A candidate selector contributes no trusted facts.
* In a mixed sequent, first assume the original ordered domains and
  premises, after checking every witness at its point of use. An opaque
  proposition or equation may reduce to truth only with a derivation
  from those facts. Use only top-level conjuncts, never the contents of
  an implication or one arm of a disjunction. Compare applications of
  the same function at mixed tuples only when each opaque coordinate is
  identical or joined by checked equality facts. Keep the scalar
  coordinates as explicit conditions. The source valuation then
  satisfies the added congruence implications. Rebuild total arithmetic
  models on observed values by the same equations as on scalar variables.
* SCHEMA-029 and CXXTYPE-016 give a sufficient proof of a positive
  observation from equality of its collection and key, provided both
  observations have already passed their own witness checks. A path
  through same-typed equations requires a conjunction of the original
  equations. Membership also requires the original membership fact.
  Build paths from conjunctions of available hypotheses. Never apply
  the converse in a premise, infer a key from an element or compare
  complete collections by the observations in a statement.
* For example, on 98367fc8 a universal equivalence of membership in
  two sets did not prove their equality. Under SCHEMA-029, SCHEMA-060
  and CXXTYPE-016 reduce positive equality of two collection parameters
  to the original universal premises. For sets require both inclusions.
  For maps also require equality of the guarded reads for every key.
  For sequences require the same length and equality of guarded reads
  for every natural index. An identical sized domain gives that length.
  Compare the bound slot after weakening and substitution. At a present
  key or in-range index both guards hold, so the two selected arms give
  exactly the required equality. The fallback arms need only type check.
  Use the entire quantified proposition in the kernel proof even when
  several conjuncts inside it contribute. Inspect only unconditional
  conjuncts within the existing relation search budget. A missing fact
  leaves the original equality opaque. No new kernel rule is needed.
* Give distinct atomic claims distinct formal tokens. Repeated occurrences
  use one token. A replayable proof of the resulting sequent uses only
  hypothesis, implication, conjunction, disjunction and absurdity, after
  introduction of the independent tokens. Check the actual proof with the
  ordinary kernel and require the structural fragment as well. Replacing
  each token with its source proposition preserves such derivations by
  induction on evidence. Disjunction elimination requires a proof of
  the restated disjunction and a separate implication from each side
  to the requested goal. A search may split only a proved disjunction.
  Check all three subproofs under the same structural restriction.
  This avoids deciding arbitrary propositions and
  requires neither excluded middle nor proof irrelevance.
* The structural variant `law 1` in
  [RFC 0053](0053-parametric-collections.md) uses checked decisions
  in positive positions. Keep the same proof restriction and restore
  the original typed declaration when reopening it. The ordinal belongs
  to the identity, even when both variants happen to give the same goal.
* For an earlier checked G |- H entails C, the application certificate
  selects a strictly earlier entry, gives its identity and argument slots,
  and must reconstruct a type-correct substitution s. Require C[s] exactly
  at the goal and discharge every H[s] in the caller's context. Thus a
  successful step follows by instantiation and implication elimination.
  Each entry is immutable. No trusted premise or cache hit can establish it.

## Trust, erasure and compatibility

The private extracted replay transport carries the canonical certificate
bytes alongside the goal for each typed entry. A missing certificate for
a reserved typed identity is malformed. The public evidence format and
ordinary replay entries are unchanged. Previously the extracted checker
received only the reduced goal of `prop_compose`. Even a valid proof of
`P ==> P` is insufficient for a declaration of `P ==> Q`.

For a direct structural Law over proposition slots and the logical
connectives, independently decode the ordered premises and conclusion.
Match their syntax against the checked goal below the token prefix.
Truth is false implying false. Equivalence is the conjunction of both
implications. Require a consistent one-to-one assignment of occurring
slots to nonzero tokens, the fixed zero anchor and the correct token
type and prefix width. Unused source parameters need no token. Check
the assignment at every occurrence in both directions. The extracted
test is executable. Given any valuation, interpreting a token by its
assigned slot makes the checked goal equivalent to the declaration.
Uniformity then recovers the source judgment without a decidability
assumption. Bound the table by the 64 slots, traversal by the two input
trees and decoding by the existing byte, node and depth limits.
For a propositional `forall_elim`, resolve the ordinal and identity
against the typed prefix before recording the new claim. Given a prior
declaration H entails C and actuals s, check the exact arity, scopes
and structural identity of C[s] with the requested conclusion. Each
slot is replaced once. For example, specializing `P ==> P` at
`Q && P` leaves Q and P in the caller's context. The prior proof has
no prerequisites, so checking the reduced truth alone would miss a
change to the requested conclusion. Rebuild the caller's implications
ending in the left fold of conjunction from truth over H[s]. The
extracted alignment test applies to this obligation too. By substitution
the prior proof at the valuation induced by s supplies C[s] after those
premises hold. Use the same rule for a chain, retaining each original
statement once. A failed earlier proof invalidates the batch.

For a single equality of value parameters implying equality of two
first-order calls on parameters, reconstruct the congruence in extracted
replay. Otherwise a private document could pair the proof of `P ==> P`
with `x == y ==> f(x,z) == f(y,x)`. The ordinary native reader already
reconstructs the goal before producing that document.

Check the ordered telescope of closed levels, rigid parameters and
functions over them. Resolve each reference against that telescope.
Check both heads, the full arity, every input sort and the result sort.
Use one proposition for the original equation in either direction.
Reflexivity projects to truth. For distinct tuples retain the first
coordinate even when reflexive, then conjoin each changed coordinate
on the right. Require the exact token prefix and ordered implication.
The semantic argument maps each tuple to the list of its interpreted
values. Equal lists give equal results for any operation, without
deciding equality on values or comparing functions.

For reference actuals check explicit or inferred sort arguments against
all signatures, including unused parameters. Rebuild the ordered
result with the actual slot map, then the conjunction from truth and
the specialized equation under the caller's hypothesis. Reuse the
earlier statement at the composed valuation. A redirected reference or
a failure in the prefix invalidates the document. Bound the mapping
by the existing telescope and certificate limits.

For any number of parameter equations, including zero, align the
negative occurrences with the ordered premises. Recover the endpoints
of each token from those occurrences, reject aliases and require
the exact token prefix. Read a positive equality path from the checked
conjunction in order, following the endpoint reached by the previous
step. This checks a given path without searching for one. For example,
given x = y and z = y, proving f(x,z) = f(z,x) uses both equations
in opposite orders for the two coordinates. A copy of the first
path does not connect the second coordinate in that order.

For an application, check the earlier result tuple in the caller's
scope, then each specialized premise as a separate positive path in
the conjunction from truth. A reflexive premise still contributes its
truth component. Recovery uses only symmetry, transitivity and
application to equal tuples, with no equality test on source values.

An application of the proposition rule with sole premise and conclusion
P can instantiate P with a call equality. The earlier reference still
requires the exact prefix identity and argument. Check the caller's
proof of truth conjoined with the entire equality obligation. Retain
the hypothesis order and token prefix while projecting the right
conjunct for the ordinary equation check. This covers the case where
no caller hypothesis is needed, including a reflexive call. Previously
the extracted driver expected a declaration with function parameters
even when the previous rule quantified over propositions.
Other projections still require the native certificate reconstruction.

The certificate reader and its deterministic reduction belong to the
correspondence boundary. Only the existing kernel judges a core proof.
No new primitive, arithmetic rule or normalization of core terms is needed
for these derived steps. Version the reduction and its evidence separately.
Independent replay must reconstruct the obligation and check its proof,
including all earlier entries. A digest detects substitution errors but
cannot authenticate a source file. The mapping of tokens to source and
the correspondence of an upstream library remain separate obligations.
Use ordinary preprocessing, proof erasure and ABI checks. Preserve the
ordinary evidence language for units containing only core obligations.

## Costs, diagnostics and alternatives

Bound certificate bytes, nodes, binder depth, arity, instantiation work and
proof depth before expansion. Traverse dependencies in order. Never expand
the proof at an application. Exhaustion, missing arguments, forward edges,
wrong types and nonstructural proofs fail closed. Report the source Law and
distinguish formation failure from a rejected proof. Syntactic matching
can reject valid theorems requiring stronger reasoning. Sampling functions
or treating an arbitrary proposition as a decidable Boolean would change
the theorem. Adding a primitive merely to abbreviate congruence would enlarge
the calculus unnecessarily.

## Applying a returned function

For `applyOp(T,f(a),x)` with `f : @Fn<T,@Fn<T,T>>`, substitution used
to demand a literal lambda. Retain the checked call as the head of an
internal application. Given a head of type `@Fn<A1,...,An,B>` and
arguments of the respective types in the same context, the result has
type B and denotes evaluation of that head on the ordered tuple.
Rewriting under binders shifts the entire head and arguments and resumes
beta reduction if the head becomes a lambda. Each traversal consumes the
existing substitution budget. Reject mismatched domains and arities,
exhausted budgets and wire attempts to supply the internal form.
For a positive equality goal use congruence on the head and arguments
at matching types. This yields neither injectivity nor extensionality.

The same interpretation applies to a witness that needs a returned
function. For example, with `f : @Fn<A,@Fn<B,C>>`, a value of A
and a value of B, the producer previously stopped after applying f
to the first value. The witness for `exists(C c){true}` uses both.
Within a supplied tree only, `reapply n` has a complete call,
dictionary invocation or earlier reapplication as its first child,
followed by exactly n arguments with n positive. Check that the entire
tree consists of total witness operations before reconstructing any
internal applications. Infer the head in the common context, then check
the ordered arguments against its result signature. A projection,
bare function parameter or literal cannot replace the producing call.
Check the ordinary result, duplicate detection and actual instance on
the reconstructed tree. Do not admit `result_call` on the wire.
Charge the producer for each copied head and bound the trials as for
other witnesses. Under substitution both application stages use the
same valuation. A missing input at either stage leaves no instance.

An outer dependent function can return a function. For example,
`@Pi(@N k){@Fn<F(k),G(k)>}` previously failed the result-kind check.
Open its entire result at the actual index i before using it as a
function from F(i) to G(i). The caller can supply F(i) but cannot
use F(j) for a different index. Check applications, forwarding and
lambda substitution by comparing all components of the nested
signature. Only closed caller types at matching positions can infer
outer type parameters. An index local to the function stays local.
The producer may use the final requested type and the input types
of a returned function to guide the choice of i. These hints supply
no equality proof. The same application limits and replay checks apply.

The function signature can also occur in an input. For instance,
`@Pi(@N k,@Fn<F(k),G(k)> op,F(k) a){G(k)}` requires the entire
operation at index k. Previously this input failed the kind check.
Open its argument and result types at the preceding actuals before
checking the operation. Explicit lambdas retain their lexical scope,
including when an application of an earlier Law substitutes a lambda
for the dependent function itself. Substitution evaluates the actual
operation at the caller's argument. It does not compare functions
pointwise or supply a missing argument.

## Selecting instances of quantified premises

SCHEMA-009, 025, 026, 029 and 067 already permit universal elimination
at a typed argument and composition of equalities. Expanding every tuple
of visible terms for a three-argument operation can exhaust the atom
budget even when one instance suffices. Allow the producer to record
the particular arguments and intermediate values it needs.

The optional `focus` projection of a structural certificate wraps the
original direct or application edge. Reconstruct the same specialized
goal, including every prerequisite, before using the projection. Open
the usual common prefix. Number universal hypotheses in source order
through conjunctions only. Retain the hypotheses in full. An `instance`
record selects one of these universals and supplies an ordered list of
total terms in the common context. Check the first domain, substitute
the actual capture-free and repeat at the next domain until the entire
leading universal prefix is consumed. Append just that consequence,
including any remaining implication. The empty list of records retains
the original universals without generating instances. It can suffice
when passing a property unchanged to an earlier Law.

An optional final `via` list splits a positive equality at intermediate
values of the same type. Require every adjacent equality, starting
and ending at the original endpoints. Each link uses the ordinary
positive reduction, including congruence, in the same context. No
intermediate equation becomes an assumption. Withhold the projection
on malformed or partial terms, missing binders, a changed dependent
index or exhaustion of the existing substitution and node budgets.

When a conjunction requires different local arguments for its parts,
the records can instead be an ordered list of `leaf` nodes. Use the
existing positive branch decomposition and require exactly one node
per leaf in left-to-right order, with consecutive indices starting at
zero. Each node contains its own selection and optional final `via`.
Start every leaf from the original common context, then introduce only
its own binders and antecedents. Keep the existing eight-leaf bound.
Require the conjunction of all reconstructed leaf proofs. In particular
an application must prove every instantiated prerequisite, even when
two prerequisites have the same carrier or one quantifies over an
empty domain. Missing, extra or out-of-order leaves invalidate the plan.

Matching, rewrite direction and path search are producer choices.
The reader never matches patterns or accepts a search verdict. For
each valuation the original hypotheses entail all selected consequences
by repeated universal elimination. Equality transitivity recovers
the requested endpoints from the conjunction of links. Neither
argument needs decidable equality, a default inhabitant, a particular
algebraic structure or a change to the kernel. Readers unaware of this
projection reject it. Existing certificates retain their meanings.

A claim left to the automation can also fail because one of its facts has
no reading in the scalar representation (SCHEMA-068): a quantified fact
about an abstract predicate, or a recurrence whose instances exceed the
bound on observations. Since 1.2.0 the compiler claims it again over a
selection of its facts (SCHEMA-097): each fact that the representation
states, a universally quantified one as it stands or else by its
instances at the variables in scope and at zero, at most sixteen after
each binder. The claim over the selection, each selected instance
(SCHEMA-091) and the use of that claim at the variables of the sequent
(SCHEMA-067) are ordinary claims under one cut (SCHEMA-070). Leaving a
premise out only assumes less, so the reader, its model, the certificate
format and the kernel stay as they are. A reading that skips what it
cannot state, or that takes an abstract proposition as an opaque truth
value, would reach the same claims and was not chosen: either enlarges
the trusted reader.

This narrows the limit that an instance must be selected by a written
term and does not lift it. For a claim left to the automation the
instances at the variables in scope and at zero are found without being
written. An instance at any other term is still written, as in
`exact h(t);`. "Every element of `concat(s, t)` is `x`" from the same fact
about `s` and `t` ([RFC 0062](0062-collection-constructions.md#limits))
needs the fact about `t` at `natSub(i, size(s))` and is refused as before.
Refused as before are also a goal about an abstract predicate that needs a
scalar step first, a claim that needs a fact which mixes an abstract
proposition with a scalar one, and a premise that applied evidence owes
(PROOF-016) and that only a selection would prove.

## Equalities that the premises state

The equality of two sequences of the context follows from equal sizes and
from a universal premise that states equal reads (SCHEMA-060). At first that
premise had to compare total conditional values, `branch(i < size(s), u,
at(s, i, u), d)`, and so to name an element `d` of the type. A Law over a
type that may have no value could not state it. The premise can now be
`forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]}`, the meaning
that `==` with a collection construction already has (SCHEMA-085,
COLLTERM-009). The reader compares it node by node: the two bounds in either
order, each read at the bound variable with its own bound as witness, the
equation in either direction, alone or as a conjunct of the universal. The
sizes are equal by the equations in force or by one sized type. A further
condition, another index, another case or the reads of another sequence is
another premise and proves nothing. The claim is replaced by the premises
themselves. The model proves the step without an element of the type
(`collection_sequence_guarded`), and the reference checker decides such a
claim again from its source (`sequence_check`).

A required equation of two values of one function is replaced by the
equations of the arguments, which imply it and do not follow from it. A
premise `P ==> f(x) == f(y)` with `P` in force therefore proved everything
but its own conclusion: the claim asked for `x == y`. Where an assumption in
force can give the equation, the claim is now the disjunction of the equation
and that condition, and the same holds for sizes, for reads and for the arms
of a conditional value. An assumption gives itself, the conjuncts and cases
of what it gives, and the conclusion of an implication, never an antecedent.
The antecedent of an implication in the goal is in force for its conclusion
alone. Either disjunct implies the equation (`required_sound`), and an
assumption proves its own statement (`assumption_required`). Every other
claim is replaced as before, by the same proposition. Trying the equation
alone was not chosen, because a Law that states an equation under a condition
and has equal arguments was proven by those.

An equation in the middle of a chain is not found where a premise states it
under a condition, or where it is the equality of two sequences that equal
reads give: state it first, as in `let e : f(x) == f(y) = d;`. The scalar
reading of SCHEMA-068 is unchanged, and so are the premises that prove the
equality of two sets or of two maps.

## Taking claims from an interface

At first a unit used a recorded typed claim only where its own automation
wrote the same certificate. The proof of a body is a chain of claims whose
certificates name each other by their places in the unit (SCHEMA-070), so
no other unit could write them, and a Law with a written proof was stated
elsewhere with that proof or not at all. SCHEMA-100 issues the chain again:
each certificate is written with the places and the identities that the
claims it names have in the importing unit.

The interface supplies certificates and kernel proofs and is trusted for
neither. The reader reduces each certificate in this unit, the kernel checks
its proof, and the Law is that claim only where the reader reads the same
parameters, premises and conclusion in both. Definitions are unfolded on
both sides, so a definition with another body gives another statement,
whatever its name. A record whose identity is not the hash of its
certificate, or whose proposition is not the one that the certificate
reduces to, is refused rather than passed over: no compiler writes one.

A certificate does not say whose claim it is. Two Laws with one statement and
one proof have the same claim, and the claim of a Law may be a step in the
proof of another. Such a claim was recorded for the first of them alone, and a
unit that stated the other was told that no interface holds a claim of it. The
interface records it once and names each Law that it is the claim of. A name
only selects which claims are asked for a Law. Whether one of them proves it
is decided by what they state, so a name on the wrong claim proves nothing.

Three ways were not taken. A name for a claim that does not depend on its
place would change every certificate and the check that a claim names earlier
ones only. Recording the written proof and running it again would let what
the importer accepts depend on its automation. Comparing recorded statements
would trust the interface for what a Law states.

A Law that only its proof makes a mathematical one (SCHEMA-008) is read as
C++ without that proof and takes no claim. Reading it as a mathematical one
because of the interface would change which other proofs of the unit can
name it. The refusal says how to state the Law instead: with a named premise,
or with its conclusion behind an `@def`.

What an interface holds is bounded, because each unit that imports it reads
all of it. The evidence of its Laws was bounded by 2 MiB at first, which that
of `<cppl/algebra.hpp>` alone exceeds, and a Law past the bound was dropped
without a word: a unit that stated it was refused, and nothing said why the
interface did not help. The bound is 16 MiB now, and an interface names each
Law that it leaves out, so the refusal gives that reason. Of 54 headers with
Laws, each included in a unit of its own, 34 lost some of them at 2 MiB, and
12 do at 16 MiB. Every unit that includes a header has its Laws with their
proofs. The Laws of the unit's own source file are therefore recorded first,
and the unit is warned where one of those is left out. That is no error: the
unit itself is proven, and an error would refuse every unit that includes one
of the 12 headers and writes an interface.

The interface of a library has the bounds of one unit's. At first it took the
Laws in the order in which the command named the units, so that order decided
which Laws it had room for, and the command said nothing of the others. It
takes the Laws of the source files of its units first now and then those of
the headers, each by name, and the command is warned where it leaves out one
of a source file. A record does not say where its Law stands, so an interface
names the Laws of the source file after all the others. Where two units prove
one statement in two ways, the library keeps the proof that supposes fewer
trusted Laws, and of two such proofs the shorter one.

## Testing and unresolved questions

Exercise standalone kernels, independent replay, hostile bytes, transitive
reuse, cost at 1, 100 and 1000 uses, native execution and the Rocq model.
The matrix records separately which dependent and inductive constructions
have a complete reduction and which still require additional derivations.
