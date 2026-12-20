# RFC 0046 — Dependent mathematical specializations

## Status

Targeted for 1.2.0. SPEC.md §10.7 governs this extension to RFC 0045.

## Motivation and goals

Source telescopes can place a closed function parameter after a value.
Some later types depend on the value itself. Erasing either the value or
its domain restriction changes the claim. A quotient also needs a check
that an operation gives the same answer on equivalent representatives.
Keep this information until it can be expressed in ordinary C++L Laws.

## Proposed syntax

```text
@quotient Magnitude(@Z x, @Z y) = x*x == y*y;
@lift square(Magnitude x) : @Z = x*x;
law lower(Magnitude m) proves (square(m) >= @Z(0));
@instantiate lower() as square_nonnegative;
```

See GRAMMAR.md §3.1 for refinement binders, dependent functions and
pairs, explicit coercions, branch evidence and transport.

## Static semantics

Lower a subtype to a restricted carrier. A dependent pair has two
consecutive value binders with an ordered dependency. A dependent
function argument is a closed lambda. Substitute actual arguments in
the domain and codomain in declaration order. Use evidence only in the
scope that introduces it. The two sides of heterogeneous equality must
first have the same type after substitution. Explicit universe lifts
retain the original carrier and the two levels until elimination.

Compile an equivalence relation to reflexivity, symmetry and transitivity
Laws over its unrestricted scalar carrier. Compile each lift to a
congruence Law with the relation as premise. These obligations are
required even when the ultimate use of the operation is trivial. All
terms expand in source order without recursive definitions. Arbitrary
higher inductive types and automatic classical principles are outside
this extension.

## Runtime semantics, trust and compatibility

As for RFC 0045 the only output is proof material about the concrete
Laws. Validation of the correspondence remains an elaborator obligation.
No runtime names, C++ semantics, ABI, trust level, kernel rules or
evidence format change. A generic calculus would allow open proofs but
would require separate evidence and replay rules. Unchecked erasure of
indices or quotient representatives would lose required premises.

## Validation

Test exact guards, branch-local proofs, distinct types, wrong level
pairs, dependent application order, non-equivalence, a representative-
dependent lift and tampered evidence. Check replay counts including
generated obligations. Keep coverage of source declarations separate
from the number of auxiliary Laws.
