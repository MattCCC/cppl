# RFC 0037: Function invariants

## Status

Proposed and implemented for review. The normative rules are CONTRACT-003 and CONTRACT-016.

## Summary and motivation

A predicate about mutable storage often belongs both at the call boundary
and at every normal return. Repeating it in two clauses can let the two
copies drift. A verified function can state the preservation requirement
once.

## Proposed syntax

```cpp
verified void reset(unsigned& value)
    invariant (value <= 8u)
{
    value = 0u;
}
```

The existing contextual word appears between optional `expects` and
`ensures` clauses. The proposal adds no global keyword. Ordinary C++ identifiers,
including a local named `invariant`, retain their meaning. Loop invariants
retain their cutpoints. There is no implicit class invariant.

## Static semantics

The predicate uses the entry clause's environment and must be meaningful at
both boundaries. The same resolved predicate becomes a precondition and a
conjunct of the normal postcondition. It binds neither `result` nor `old`.
A mutable reference or receiver member therefore observes the entry version
and the post-state version respectively. Quantified variables stay bound
inside their own predicate. The value-returning function still owes its
ordinary result specification. Capabilities belong in `expects`.

The two predicates enter the ordinary rules for dispatch, recursion, call
composition, refinement, definedness and cross-unit interfaces. No fact
about a new state becomes available before the corresponding call obligations
hold. No assertion is required inside the body or on exceptional exit.

## Runtime semantics, erasure and compatibility

Only the clause erases. No check runs, including at a call from ordinary
C++. Existing function types, overload resolution, calling conventions
and representation are unchanged. Clang resolves the same projected
predicate for both occurrences, including in an instantiated template.
The syntax does not reinterpret an ordinary declaration as verified.

## Soundness and trust

Elaboration must include both occurrences, reserve the result slot at exit,
and apply the existing constructor and destructor lifetime checks. The
verification conditions use ordinary implication, universal quantification
and substitution. No kernel rule, axiom, solver assumption or new VIR node
is required. Source replay that can name only one postcondition probe must
decline combined predicates.

## Alternatives and tests

Two explicit clauses remain equivalent. Implicit preservation at every
statement would reject temporary violations and would change the semantics
of a call boundary. The contract boundary tests cover branches, mutation,
quantifier binding, unproved entry, lifetime, clause order and native erasure.
