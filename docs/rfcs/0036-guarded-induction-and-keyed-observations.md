# RFC 0036: Guarded natural induction and keyed observations

## Status

Accepted. `STATUS.md`: `IMPLEMENTED` (Case analysis and induction status, "Mathematical-natural induction"). Implemented at `cppl-kernel-0.17.0` and
`cppl-core-0.17.0`.
The normative rules are `SPEC.md` CXXTYPE-006, CXXTYPE-015, CXXTYPE-016,
INDUCT-001 and TERMINATION-008. The kernel rules are stated in
[KERNEL.md](../KERNEL.md), sections 5 and 11, and what they add to the trusted
computing base in [TRUST.md](../TRUST.md).

## Summary

The specification defines induction over `@N` and the proof-only collections
`@Seq<T>`, `@Set<T>` and `@Map<K, V>`. The kernel needs two additions to check
them. Its induction rule accepts a universal over `@Z` whose binder carries the
guard `0 <= n`, and its element observation accepts a key of any type on a
nominal lookup. No axiom, solver verdict or syntax is added.

## Motivation

CXXTYPE-012 represents a natural as a mathematical integer with the membership
`0 <= n`. INDUCT-001 needs a predecessor in that domain. A later binder or another
premise may stand between the variable and its membership, so the kernel must find
the membership of the variable it inducts on. A check that accepted any
nonnegative variable would permit induction over an unbounded domain.

A mathematical map may have a key that is not an integer. The observation of a fixed
array is indexed by a machine integer and cannot state the type of such a lookup.

## Goals

- Induction over `@N` in both forms of the language, checked by the kernel.
- Lookup in a collection by a value of its declared element or key type.
- No new logical assumption, and no change of the finite unsigned rule.

## Non-goals

- Induction over `@Z`, collections or pointer structures.
- Operations that build or change a collection; `SPEC.md` defines no syntax for them.
- A relation between a mathematical collection and a runtime container.

## Static semantics

**Natural induction.** The goal is `forall n : @Z, P'(n)`, where `P'` states the guard
`0 <= n` of that binder, under any later universal binders and as the premise of any
implication conclusion. The kernel locates the exact guard of the selected binder,
removes it, keeps every other premise and so recovers the motive `P`. It then
states both premises of the rule itself:

```text
P(0)
forall n : @Z, 0 <= n ==> P(n) ==> P(n + 1)
```

The addition is exact, so no upper bound is stated. A missing guard, and a guard of
another variable, are refused. The rule for a finite unsigned type is unchanged and
keeps its range premise (INDUCT-002).

**Keyed observation.** `elem(t, u)` is well formed for a value `t` of the nominal type
`cppl:math:lookup` with exactly two arguments, a key type and a result type, when `u`
has the key type. Its type is the result type. The observation is total and
uninterpreted: it is evidence of neither presence, valid storage nor finite support.
The kernel can conclude that equal lookups yield equal results for equal keys, and
nothing else about them.

**Collections.** The obligation generator represents a collection by observations: the
length and elements of a sequence, the membership of a set, the membership and values
of a map. It states finiteness, the membership of elements, keys and values, and
extensional equality as ordinary propositions over these observations, and owes the
bound or key membership of each `at`. The kernel has no collection type.

## Runtime semantics and erasure

None. Both forms occur only in specifications and evidence, and erase completely.

## C++ interoperability

The spelling, layout, lifetime and ABI of C++ declarations are unchanged. `size`, `at`
and `contains` have their proof meaning only where Clang resolves them to the
declarations of the analysis namespace, so an ordinary C++ function of one of these
names is unaffected.

## Safety

The induction premises are the standard principle of the nonnegative integers. Their
soundness depends on the guard belonging to the selected binder, which is why the
traversal matches the exact variable after accounting for later binders. The keyed
observation is sound in any interpretation that maps the lookup to a total function.
Everything a program proof needs beyond congruence, such as `i < size(s)` before
`at(s, i)`, is an obligation and never a consequence of typing.

## Trust impact

The kernel grows by the guard traversal, the second form of rule 15 and the typing of
the keyed observation. The compiler's lowering of collections grows as well: that the
generated propositions state CXXTYPE-015 and CXXTYPE-016 is trusted correspondence
([TRUST.md](../TRUST.md)). The Rocq model contains both kernel forms
(`formal/rocq/Checker.v`) and the correspondence of `@N` (`formal/rocq/Domains.v`).
Those are results about the model. The refinement of the native kernel is milestone
M7 and is open.

## Alternatives considered

- A distinct kernel type for naturals duplicates the integer arithmetic and needs
  transport for every arithmetic certificate.
- Encoding keys as machine integers needs an injective conversion for each key type.
- Kernel collection types with their own equality enlarge the kernel by rules that
  propositions over observations already express.

## Drawbacks

Equality of two collections is a proposition about their observations rather than an
equality of the kernel, so `rewrite` does not replace one collection by another. The
expansion of these propositions is bounded, and a type beyond the bound is refused.

## Testing strategy

- `kernel_induction_test`: accepted guarded forms, missing and misplaced guards, guards
  under later binders, and the finite rule unchanged.
- `e2e_integer_domains` and `e2e_refined_quantifiers`: the language forms and collections.
- `negative_integer_domains`: refused subjects, unproven bounds and keys, reserved spellings.

## Compatibility

Evidence, interface artifacts and caches bound to an earlier core are refused and must
be produced again. Programs without these forms keep their meaning.

## Unresolved questions

None for the two kernel additions. Operations that build collections need their own
proposal.
