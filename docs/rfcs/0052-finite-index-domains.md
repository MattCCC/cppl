# RFC 0052 — Finite index domains in mathematical Laws

## Status

C++L 1.2.0. Extension of [RFC 0050](0050-typed-law-replay.md).
[SCHEMA-010 and SCHEMA-031](../SPEC.md#107-mathematical-law-schemas) govern.

## Summary and motivation

In 98367fc8 a predicate on the empty finite domain and the assertion
that three positions suffice to avoid two given indices both failed
during formation. Both require the bound inside a type. Retain the
existing grammar, including the scope of the expression inside `@Fin`.

```cpp
law vacant(@Fn<@Fin<@N(0)>,@Prop> p)
    proves((forall(@Fin<@N(0)> i){p(i)}) <==> true);
law fresh(@N n,@Fin<n> x,@Fin<n> y) expects(two : @N(2)<n)
    proves(exists(@Fin<n> j){value(j)!=value(x) && value(j)!=value(y)});
```

## Static semantics and substitution

If G proves n has type `@N`, then G proves `@Fin<n>` is an ordinary
level-zero value type. In an environment g its elements are naturals k
with k strictly below the interpretation of n in g. Substitution acts on
the bound in the prefix before extending it by the new index. Opening a
dependent call or pair uses the actual argument or projection. A lambda,
field, helper or branch returning an index must give exactly that type.
A function out of an empty domain need never produce a result. A function
into an empty domain cannot be applied without an actual argument.

Use `value` for scalar observation. Type formation gives no implicit
integer conversion, cast, general equality, collection key or inhabitant.
An argument with a different bound is ill typed even when an arithmetic
fact equates the bounds. A malformed body is ill typed even at zero.

## Proof obligations and evidence

Check the whole declaration first. A universal index introduces the
strict upper bound as a premise. An existential index requires the bound
and its property for the same witness. In either polarity a universal at
literal zero is true and an existential at literal zero is false.
For opaque predicates use an actual of the same type or a fresh local
witness on elimination. Do not select an arbitrary element.
An unconditional universal premise at the same domain supplies a matching
conjunct at the actual witness. Align both scopes before comparing the
domains and bodies. This step gives no inhabitant, even at a symbolic bound.

To avoid k values, partition k+1 consecutive candidates. Once one side
has as many exclusions as positions, search the other side with every
unclassified value still present. Split on the actual comparison and
prove the complete instance in each branch, including every exclusion.
The partition is a search strategy. Exhausting its work or evidence
budget leaves an unresolved obligation.

For the scalar existential projection, use a fresh mathematical integer z.
Require both 0 ≤ z and z < n before the property at z. Shift each outer
observation by one. The bound is evaluated in the enclosing telescope.
For a natural witness retain just the lower guard. The original declaration,
all indices and the evidence for the selector survive independent replay.
Kernel existential introduction checks the whole conjunction. This uses
the existing calculus and the checked scalar fragment in `TypedLawReplay`.

An application independent of the witness may be observed in the outer
telescope. An application on that witness requires a different step.
For an actual t of the exact domain the stronger property
`i == t && P(t)` suffices for `P(i)`. For finite indices compare
`value(i)` and `value(t)` in this reduction only. The projection is
injective within one fiber and no proof of a bound is observable.
Choose an actual from a positive equality conjunct or from the argument
of a corresponding predicate in a premise. Check the type of the
actual in the outer scope. Substitute throughout the original property
and recheck it, retaining all other conjuncts and the equality guard.
Never turn a single observed result into a function on all indices.
The same rule applies to a natural existential with its lower guard.
Unknown predicates still require evidence. A failed search establishes
neither the predicate nor its negation.

## Quantification at a symbolic bound

The obligation for `n==@N(0) ==> forall(@Fin<n> i){p(i)}`
previously used an arbitrary token for the predicate. Neither the
token nor a search over a sample can justify it. SCHEMA-010 and
SCHEMA-026 apply to n in the original environment, even under another
binder or inside an equivalence.

Write Z for the proposition n equals natural zero. The universal U
is equivalent to Z or U. The existential E is equivalent to
the conjunction of not Z and E. At zero, use impossibility of a
strictly smaller natural. Every actual witness proves n is positive.
For a constant body P replace the repeated U or E with P. At a positive
bound select the index with value zero, with its strict upper proof.
Split on the natural bound only. No decision for P is needed.
Normalize a natural lower test `@N(0)<n` to not Z and an upper test
`n<=@N(0)` to Z. Neither rule concerns a signed operand.

The `finite` certificate wraps exactly one structural `direct` or
`forall_elim` edge at ordinal zero. The original interface, typed tree
and dependency identity remain mandatory. Check all bodies and the
actual substitution first. Transform the proof obligations only,
including the premises at a use. Recurse through logical connectives
and quantified bodies. A constant body must be valid in the preceding
scope with all inner binders shifted down. A later bound using the
index counts as a dependency. Otherwise retain the binder and the
complete property inside its guard. Each rewrite is an equivalence
in both polarities. Replay reconstructs the guards and checks the
ordinary structural proof. Reject malformed, unused or nested wrappers
and exhausted traversal budgets. Existing certificates keep their
original sequents.

### Natural comparisons with one

For example, the structural projection previously left
`exists(@Fin<n> i){P} <==> (@N(1)<=n && P)` unresolved for an
opaque P. Under SCHEMA-010, extend the projection relation with
`n < 1` reducing to Z and `1 <= n` reducing to its negation.
Both follow by cases on n. Neither introduces a binder or changes
the substituted operand. Require the exact natural literal in the
indicated position. In particular `n < 2` permits n equal to one.

Try the original certificate first. A distinct `finite_unit` wrapper
uses the same edge grammar, scope, work limits and proof as `finite`.
Require a finite quantifier and at least one such comparison. This
preserves old proof goals and uses no new primitive inference.

## Compatibility, costs and validation

The extension affects proof-only positions. No C++ keyword, object, calling
convention, erasure rule, solver authority or kernel primitive changes.
An unchanged well-typed certificate keeps its source tree. Reconstruct the
goal before checking evidence and require the consumer's matching telescope
and dependency prefix. Walk only bounded syntax, never a range of n indices.
The usual depth, slot, node, substitution and proof budgets reject overflow.

Check both examples with separate recheck, differential replay and explicit
reuse. Mutate the domain, binder, strict bound, selector, signature and
scope. Test zero, wrong calls, an insufficient bound and empty witness
search. The [acceptance matrix](../evidence/typed-laws.md) tracks evidence
for the C++L claims separately from upstream correspondence.
