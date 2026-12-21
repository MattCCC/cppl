# RFC 0053 — Parametric sequences and multiplicities

## Status

C++L 1.2.0. [SPEC §10.7](../SPEC.md#107-mathematical-law-schemas)
governs SCHEMA-005, 009, 011, 014, 020, 021, 028, 031, 032 and 066.
This complements [RFC 0051](0051-family-and-structure-telescopes.md).

## Motivation and syntax

A vector of A retains A even when its size is zero. Its element type
need not be a scalar. Source declarations can quantify over lengths
before their element type. Keep that order in the typed prefix.

```cpp
law dimension(@Level u, @N n, @Type<u> A, @Sized<A,(n)> v)
    proves(size(v)==n);
law self(@Level u, @Type<u> A, A x)
    proves(@N(0)<((x==x) ? @N(1) : @N(0)));
```

No new operator is needed. A rigid parameter can be a sequence element.
The sequence has the same level. Its elements have the exact substituted
type and a read still needs the named bound for that sequence. Transport
reindexes the same sequence in the direction of the supplied equality.
A type parameter appearing after a value has no retroactive scope.

## Constructive interpretation

A Boolean decision for equality on A can be supplied as an actual
function d with a checked premise
`forall(A a,A b){holds(d(a,b)) <==> (a==b)}`.
Only that sort and that function benefit. Retain the premise and all
of its dependencies on reuse. A finite map from A to naturals used
for multiplicities requires this reflection, plus the same evidence
of membership for each lookup as any other finite map. There is no
implicit zero at an absent key.

A singleton or replicate need not supply such a decision at all.
For comparisons of multiplicities only, interpret a guarded count
`(x==y) ? n : @N(0)` by its positive thresholds. It reaches positive k
exactly when x equals y and k is at most n. An ordinary natural reaches
k exactly when k is at most that natural. Adding literal zero on either
side preserves thresholds. Compare by inclusion or mutual inclusion.
The test for positive multiplicity uses threshold one. This interpretation
requires no case split on equality. In particular a positive count
supplies actual equality evidence. For any supplied correct decision
the thresholds coincide with those of the ordinary conditional count.

This notation cannot yield an arbitrary natural, a Boolean decision,
or an inhabitant of a possibly empty type. It cannot appear inside
an unrestricted numeric operator or callable argument. A choice at a
decidable guard still checks both branches and their definedness, even
if the result is independent of that guard. No new parameter or axiom
is added to a source theorem.

## Proof obligations, costs and compatibility

Check type identity, the original guard, both arm types, zero and all
scopes before reducing comparisons. For a guarded pair (P,m), (Q,n)
threshold inclusion is equivalent to
`(P && @N(0)<m) ==> (Q && m<=n)`. This follows by choosing threshold m
in the positive case. For the converse use transitivity. For a bare count
use true as its guard. Check symmetry by the equality rules. Construct
proofs for bounds and arithmetic with the existing kernel. For sequence
membership use a bounded position and its exact element, even under a
map. No finite sampling or fabricated default element is involved.

Reconstruct from the original typed tree at every replay and interface
use. Preserve all earlier domain guards. Bound traversals, substitutions
and copies. Reject type, level, decision, index and witness mismatches
before issuing proof status. Report the failing construct at the Law.
Compare native and extracted replay including forged artifacts, empty
sequences, an incorrect branch and a reversed transport. Verify the
threshold and sequence lemmas in Rocq. Check erased projections and
object linkage. C++ execution, ABI, trusted premises and kernel rules
are unchanged. Upstream correspondence still requires the separate
argument of SCHEMA-065.

## Alternatives

Universal decidable equality would introduce a new assumption. Giving
the unknown guard a fresh Boolean loses positive equality evidence.
A finite map alone needs decidable lookup and a finite support proof.
The threshold interpretation suffices for comparisons without those
assumptions.

## Proof of an observation under a decision

For a checked choice at guard G, equality to z in positive position
follows from both `G ==> yes == z` and `!G ==> no == z`. Keep each
observation inside its own implication. Never assume either guard
outside its branch. This reduction is sufficient only in positive
position. It does not apply to a guarded multiplicity without a decision.

For `P || !P`, a checked `holds(b) <==> P` in the same scope suffices.
Reconstruct that exact proof obligation, retaining the Boolean,
argument positions and both implications. At true apply the forward
implication and at false use the reverse implication to refute P.
At a guard `holds(b)` the same equivalence permits checking the arms
under P and its negation. Include the equivalence itself in the goal.
Only unconditional conjuncts or checked universal instances in the
common telescope can supply the equivalence. Without this evidence
the ordinary disjunction rules still apply. The proof does not give
a decision on an unrelated predicate or at a different argument.

The structural certificate `law 0` keeps the original sequent. For
example `((holds(b)?x:y)==z) <==> ((holds(b)?x:y)==z)` can use the
same opaque equation in both directions. Expanding just the positive
occurrences can lose that proof. The producer may request `law 1`
to check the sufficient conditions above when the original proof
search fails. This is a separate bounded attempt. Its ordinal enters
the identity of the complete certificate. Replay follows exactly the
requested projection, retains the original statement for specialization
and rejects any other structural ordinal. The same uniform proof
restriction applies to both. The scalar certificates are unchanged.
