# RFC 0045 — Mathematical Law schemas

## Status

Targeted for 1.2.0. The normative contract is SPEC.md §10.7.
The release must distinguish a checked specialization from a generic proof.

## Motivation and goals

The pinned corpus contains 290,827 propositions. The binder profile found
231,050 with type parameters and 76,948 with function parameters. Translating
one theorem per carrier by hand loses the structure needed to repeat a port.
A schema retains that structure. Its applications must make every operation,
hypothesis and type choice explicit.

## Proposed syntax

A math unit is a separate, proof-only input. This example asks for a Law
about the identity function at a specified type.

```text
law identity(@Type T, @Fn<T,T> f, T x)
    proves (f(x) == x);
@instantiate identity(@Z, lambda (@Z y) { y }) as integer_identity;
```

`identity` is an open obligation. Substituting a constant function for
`f` in this example produces a different obligation which must fail.
See GRAMMAR.md §3.1 for definitions, universe parameters, families, named
hypotheses, dictionaries and inductive constructors.

## Static semantics

Type arguments and operation dictionaries are explicit. Checking is at
specialization, as for a dependent C++ template. Substitution uses lexical
bindings. In particular a lambda cannot use a later binder. A dictionary
supplies expressions, never evidence of algebraic laws. A proof parameter
may discharge a matching bound only within its hypothesis scope. The bound
remains in the emitted implication. A level checks type formation and cannot
appear as an integer in a proposition.

Definitions expand in a well-founded declaration order. Finite enumerations
have an exact tag range and the zero/successor inductive has the natural
carrier. Exhaustive matches use disjoint constructors. No induction
principle or equality axiom is imported. This first lowering leaves general
recursive datatypes, arbitrary elimination into types, unrestricted higher
universes and parametric kernel proof objects open.

## Runtime semantics, erasure and compatibility

The separate input mode does not dispatch on C++ words or filename suffixes.
There is no preprocessing of the math unit. An ordinary C++ translation
unit keeps its tokenization, overloads, template instantiations, constexpr
rules, exceptions, standard library, FFI and ABI. The generated concrete Laws
are ordinary verification input. Only those Laws can be reused by inclusion
in a C++L translation unit, and they go through its normal proof gate.
No math-unit declaration has runtime storage or execution.

## Safety, trust and diagnostics

The kernel calculus, proof format and assumption policy stay unchanged.
The source-to-obligation correspondence includes the new elaborator. Its
output is inspectable. A target statement is not a certificate for the
source theorem under other substitutions. Refuse ambiguous bindings,
unmatched bounds, ill-kinded types, cyclic definitions, incomplete matches,
nonterminating expansion, exhausted limits and any failed concrete proof.
Identify the input and offending token or the emitted Law and failed goal.
No route supports trusted declarations, external callbacks or raw C++ text.

## Alternatives and drawbacks

A new dependent kernel could eventually prove a schema once for arbitrary
types. It requires a corresponding calculus, serialization, replay and
mechanization. Erasing all carriers to integers would instead conflate
unrelated types. Specialization gives a smaller independently replayable
obligation at the cost of repeating work for different applications.
Source checking and proof replay must be tested separately.

## Testing strategy and open work

Compare exact generated propositions, including domain guards. Exercise
nested shadowing, instance and universe mismatches, recursion, incomplete
matches, name collisions, malformed syntax, false instances and tampered
evidence. Check a combined client, ordinary C++ identifiers and the empty
runtime projection. Track unrepresentable source operations in the import
queue. The number of schema declarations never contributes to the published
Law count.
