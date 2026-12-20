# RFC 0047 — Mathematical arithmetic and finite collections

## Status

Targeted for 1.2.0. SPEC.md §10.7 governs the additional math operations.

## Motivation and goals

Natural subtraction in Lean saturates at zero. Its integer division rounds
differently from C++L and its total operators assign results at zero.
Blind replacement by the corresponding C++L tokens changes the Law.
Likewise, finite sets and maps already have mathematical verification
types, whereas an unrestricted set of integers need not be finite.

## Syntax and static semantics

Use the math-unit calls listed in GRAMMAR.md §3.1. For example,
`natSub(x,y)` is zero when y exceeds x. For an integer dividend a and
nonzero divisor b take the truncating quotient q and remainder r. If
r is negative, the Euclidean quotient is q minus the sign of b and the
remainder is r plus the absolute value of b. The correction preserves
a = bq + r and gives a nonnegative remainder strictly below |b|.

Guard every partial operation in the concrete expression. A total
operation may not add a premise excluding any input. A partial map
lookup must keep the original membership hypothesis. The caller must
justify any upstream representation as a finite collection. Set membership
forgets neither multiplicity in a sequence nor the domain of a function.

## Compatibility, trust and validation

The operations live only in math units. No native ABI, C++ evaluation,
kernel, trust or proof rule changes. An alternative of assuming a nonzero
divisor would lose the zero case. Check source identities in the pinned
environment and replay actual Laws, including zero, all sign combinations,
and failed membership proofs. A failed replay stays failed even if a
different representation could be easier to prove.
