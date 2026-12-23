# RFC 0049 — Parametric Laws in ordinary C++L

## Status

Targeted for 1.2.0. Supersedes the public schema and driver proposals
in RFCs 0045 through 0048. [SPEC §10.7](../SPEC.md#107-mathematical-law-schemas)
and [GRAMMAR §3.1](../GRAMMAR.md#31-mathematical-law-units) govern.
The earlier specialization format remains an offline importer format.

## Motivation and goals

Proving equality preservation separately for each closed function
repeats the same proof. Conversely, testing the identity function
cannot establish that every function preserves order. Every source
Law needs a proof for its entire declared domain, once, before use.
The command line should be the ordinary C++L command line.

## Syntax and static semantics

```cpp
law equality_preserved(@Type T, @Type U, @Fn<T,U> f, T x, T y)
    expects (x == y)
    proves (f(x) == f(y));

law transitive(@Z x, @Z y, @Z z)
    proves (x <= y && y <= z ==> x <= z);
```

A type parameter binds a fresh sort. A function parameter binds a pure
total function of precisely that signature. Keep the two sorts distinct
even if a proof representation for both uses identical core types.
All parameters are universal. Specialization uses the checked theorem,
substituting arguments simultaneously and retaining the instantiated
premises. No source selector, filename convention or public specialization
directive is required. A failed general proof fails the declaration.

For example, the following Law uses `equality_preserved` above. The
arguments select the order of the two operands and determine both
abstract types. The earlier theorem's equality premise is required.

```cpp
law reverse_binders(@Type A, @Type B, @Fn<A,B> op, A v, A u)
    expects (u == v) proves (op(u) == op(v))
{ exact equality_preserved(op, u, v); }
```

With matching binder order, `exact equality_preserved;` suffices.
The offline import notation `@instantiate` can still describe a concrete
candidate for independent checking. Success for that candidate provides
no evidence for an unproved universal declaration.

The ASCII tokens `==>` and `<==>` are the only implication and
equivalence. `p->field` is always a C++ member expression, including in
a consequent. Keep `<=>` and
`operator==` in templates with Clang. A match separator remains `=>`.
Original imports
are immutable. Any rendering for new syntax is a separate artifact.

## Finite observations of a universally quantified function

The first lowering uses a quantifier-free fragment with equality,
conjunction, implications, scalar arithmetic and first-order calls.
For an arbitrary valuation, collect all subterm values by sort in
dependency order. A sort with decidable equality admits an injective
numbering of this finite list by first occurrence. This works even
when the carrier itself is infinite. Keep concrete scalar values unchanged.
For each function take the graph on the arguments actually observed.
All repeated inputs have the same output by functionality. This gives
a finite map containing each required key. Nested calls are handled
from the inside out. Check membership before each lookup.

Induction on terms preserves the result, and injectivity reflects and
preserves equality. Induction on the supported connectives therefore
transfers a kernel proof for **every** map satisfying these membership
conditions to the original valuation. Every valuation has such a map.
No bound on the number of source values, countability axiom or
assumption about the function outside the observations is used.
A counterexample in the source would give a counterexample in the
lowering. A rejected stronger target proves nothing. This argument
does not extend to function equality, quantification over calls,
partial functions, arbitrary proposition decisions or operations on
the numeric codes. Refuse those uses unless a separate rule covers them.

## Runtime semantics, erasure and C++ compatibility

All proof declarations erase. A source containing only Laws has no
runtime statements. Mixed files keep native expressions, declarations,
templates, ABI, exceptions, constant evaluation, RTTI and FFI under
Clang. Math markers are recognized as tokens only in formal contexts.
No replacement is made in C++ strings, comments or Objective-C++ words.

## Safety, trust and diagnostics

The kernel checks ordinary evidence with its existing rules. The
correspondence from the typed source to the proof obligation remains an
elaboration responsibility. Keep the full source, type identities and
substitution in the correspondence record. Replay of a projected claim
alone does not certify the source mapping. No solver, dictionary or
imported proof supplies an axiom. Report source location, failed stage
and reason on unsupported syntax, kind mismatch, exhaustion, unsupported
evidence or inability to prove the universal claim. Reject a request for
a closed instance as a replacement for the general obligation.

## Alternatives and drawbacks

A separate schema declaration makes specialization a second public
meaning for a Law. Selecting the meaning by a driver switch makes
identical declarations stand for different claims. An exhaustive
cross-product of applications increases work with library size.
Universal checking requires a stronger proof than a single instance.
The finite observation lowering also creates membership obligations
and is incomplete for higher-order inputs. General type-level proofs
outside that fragment require further evidence work.

## Validation and release criteria

Check positive and negative generic Laws, irrelevant binder renaming,
distinct sorts, unsupported operations, nested functions, the false
identity and monotonicity claims, and a valid closed instance alongside
a false general claim. Exercise ordinary C++, mixed sources, members,
template arguments, comparison operators, precedence and grouping.
Check projection and standalone evidence replay, mutate the claim and
evidence, and measure repeated applications separately from proof
construction. Never count application sites as independent theorems.

## Open work

Track coverage in [STATUS.md](../STATUS.md). Full dependent proof terms and
arbitrary higher-order elimination require their own checked evidence
paths. Laws are shared across compiled interfaces as
[RFC 0050](0050-typed-law-replay.md#taking-claims-from-an-interface)
describes (SCHEMA-100).
