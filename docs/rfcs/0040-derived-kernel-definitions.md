# RFC 0040. Dependent families and structural recursion by expansion

## Status

Proposed for review in 1.2.0.

## Motivation and scope

Give clients of the first-order kernel reusable checked operations for
DEP-001 through DEP-009 and TERMINATION-001, TERMINATION-002 and
TERMINATION-007. Existing C++L syntax and defaults stay in force. A family
denotes a formal type with a fixed carrier and value-dependent membership.
A recursive definition has a base equation and a successor equation.
Neither operation can issue proof acceptance.

## Static semantics

Bind the family indices in declaration order followed by the carrier.
Check the quantified predicate by the identity implication. Apply the
indices outermost first by capture-avoiding substitution under the
remaining binders. The result still binds the carrier. Applying that binder
gives the proposition a crossing owes. The same index tuple specializes
the separate domain requirement and both operands of dependent equality.
Check types even at unused parameters. An open instance is a proposed
formula in the caller's context. Its enclosing obligation still owes
definedness, type checking and proof. Nominal identity, stability and
source conversions stay with the resolved declaration.

For primitive recursion, given parameters x, rank n and result type R,

    f(0,x)   = base(x)
    f(k+1,x) = step(x,k,f(k,x))

The two extra step binders are the mathematical integer predecessor
and an R. The only recursive reference is the latter binder. Check both
bodies against the earlier context, even for zero. At a requested natural
rank emit fresh definitions in ascending order with the predecessor
result bound by a call to the preceding definition. Keep the step as
one definition to share its evaluated argument. The expansion is bounded
and transactional. Ordinary definition admission independently rejects
cycles, undeclared calls and ill-typed bodies. No general fixpoint,
mutual recursion in kernel terms or unfolding of recursive C++ is proposed.

## Trust, erasure and compatibility

These are derived kernel operations. The trusted checker receives only
the existing terms, definitions and evidence. They introduce no axiom,
conversion, primitive type, universe, elimination rule, wire tag or
change to reduction. Core and kernel 0.17.0 remain the replay format.
The correspondence of generated obligations remains trusted. Both operations
are proof-only with no runtime storage, ABI or source change.

## Alternatives and costs

A native recursive reduction rule would also require changes to every
consumer of evidence. Expansion uses space linear in the requested rank
and keeps the normalizer's depth and fuel limits. The finite expansion
does not compute at a symbolic rank. Use induction to prove universal goals.

## Validation

Test malformed and mistyped families, exchange of indices, capture, unused
arguments, rank boundaries, failures midway through admission, and false
equations. Compare repeated evaluation with an independent recurrence.
Mechanize substitution and the interpretation of ordered definitions.
Keep native correspondence separate from model soundness.
