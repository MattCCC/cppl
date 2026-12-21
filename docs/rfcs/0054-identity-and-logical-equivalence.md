# RFC 0054 — Identity and logical equivalence in typed Law replay

## Status and scope

Design analysis for C++L 1.2.0. [SPEC §7.8](../SPEC.md#78-disjunction),
SCHEMA-029, SCHEMA-060 and SCHEMA-065 govern these cases. No syntax,
equality rule, trusted principle or change of source statement is proposed.

## Motivation

A source declaration can quantify over functions, yet ask for equality
of two particular functions. For example, the `AddAut.coe_one` candidate
contains equality at a function type. `AccPt.eq_1` uses equality at
the type of propositions. `AddCancelCommMonoid.ext` depends on equality
at a curried function type. Supplying the missing declarations and
typing their applications does not justify these equality judgments.

## Judgments and obligations

* For propositions P and Q, a proof of `P <==> Q` gives two implication
  proofs. It supplies no rule for substituting P for Q in a family
  indexed by propositions. A source equality at this sort needs a
  separate interpretation of identity, substitution and transport.
* For f and g, `forall(T x){f(x)==g(x)}` concerns their results in a
  common codomain. Dependent functions require the same fiber at x.
  Substitution at a function type would require justified extensionality
  for every permitted use, including uses in dependent positions.
  Finite graph observations of calls cannot supply that rule.
* The same distinction applies to a dictionary and its projections.
  Retain the actual instance in dependent arguments even when the
  observed fields agree. A collection with an extensional interpretation
  has its own full-domain proof obligations under CXXTYPE-016.
* From a supplied witness t, replay can check its domain and the
  property at t. Existence for each argument alone does not provide a
  function selecting witnesses. An empty fiber cannot supply an actual.

## Constructive boundary

Four refused source formulas illustrate why checking both implications
in the current logic is necessary. For arbitrary P and Q, assume each
proposed equivalence universally in turn.

* `((P ==> Q) && (!P ==> Q)) <==> Q` gives excluded middle on
  substituting `P || !P` for Q. Both implications on the left are
  immediate by disjunction introduction.
* `!((P && !Q) || (Q && !P)) <==> (P <==> Q)` gives double negation
  elimination on taking Q to be true.
* `((P && !Q) || (Q && !P)) <==> (P <==> !Q)` gives excluded middle
  for Q on taking P to be its negation.
* `((P && !Q) || (Q && !P)) <==> (!P <==> Q)` gives excluded middle
  for P on taking Q to be its negation.

The last two substitutions make the right side reflexive. Eliminating
the resulting disjunction on the left proves the indicated instance
of excluded middle. No such decision for arbitrary propositions is
available from a binder. A checked decision at a particular proposition
or a supplied disjunction can support case analysis there. Adding one
to a source declaration would change the import.

## Trust, diagnostics and compatibility

Reject unsupported equality during formation. Report a well-typed
formula without a proof as an unresolved proof obligation. Preserve
the source identity and all missing dependencies during import.
The verifier cannot infer an equality or a decision from the spelling
of a source symbol. There is no new runtime representation, change to
C++ lookup, ABI, erasure, termination, refinements or kernel evidence.

## Validation

The [acceptance matrix](../evidence/typed-laws.md) records the local
samples separately from upstream correspondence. The typed Law suite
checks both branches of a supplied disjunction and refuses `classical`,
function comparison and decisions on opaque propositions. It checks
map equality on the whole key domain, refusal of a single observation,
and rejection of a changed equivalence in `one-way.ev`.
