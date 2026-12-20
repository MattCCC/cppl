# RFC 0051 — Ordered parameters for families and structures

## Status

Draft for discussion. This proposal has no effect on the 1.2.0 grammar
or evidence. [SPEC §10.7](../SPEC.md#107-mathematical-law-schemas) remains
authoritative. Adoption needs a language decision and a specification
change before implementation.

## Summary and motivation

SCHEMA-019 and SCHEMA-021 describe a single family index. SCHEMA-023
requires one level-zero structure carrier. A family of vectors depends
on both the element type and the length. An action can depend on two
carriers and a particular operation on one of them. Dropping any one
argument can make two incompatible applications share a proof.

The proposal generalizes those headers to ordered telescopes. It leaves
instance search, implicit arguments, new built-in models and direct
comparison of propositions, functions and dictionaries out of scope.
A signature alone supplies no algebraic Law.

SCHEMA-031 independently restricts finite indices to direct schema
parameters. For example, a predicate of type `@Fn<@Fin<@N(0)>,@Prop>`
and an existential with a `@Fin<n>` binder remain outside this proposal.
Adding arguments to a family would not admit either form. An importer
would still need a separately checked representation of that domain.

## Proposed syntax

The following example illustrates the proposed forms.

```text
@structure ProductOp(@Level u, @Type<u> A) {
    @Fn<A,A,A> mul;
}
@structure Action(@Level u, @Type<u> A, @Type<u> B,
                  @Instance<ProductOp<u,A>> d) {
    @Fn<A,B,B> act;
}
law pointwise(@Level u, @Type<u> A, @Type<u> B,
              @Instance<ProductOp<u,A>> d, @Instance<Action<u,A,B,d>> s,
              A x, A y, B z)
    expects(x==y) proves(s.act(x,z)==s.act(y,z));

law indexed(@Family(@Level v, @Type<v> T, @N k){@Type<v>} V,
            @Level u, @Type<u> A, @N n,
            @Fn<V(u,A,n),@Prop> p, V(u,A,n) x)
    expects(p(x)) proves(p(x));
```

Add an alternative family type with a parenthesized binder list and
a braced result universe. Generalize structure parameters, family
arguments and instance indices to nonempty lists. A family literal
uses the corresponding list of binders and a value type as its body.
Resolve each argument using the expected binder kind after parsing the
whole list. A bare level or identifier has one interpretation at that
position. In an angle list require parentheses around value comparisons
that could consume a closing angle. Preserve existing unary spellings
and their existing level rules. A dictionary constructor in an expected
instance position still supplies every field in order.

## Static semantics

Let Δ contain the ordered binders xᵢ of types Bᵢ. Check Bᵢ only in the
prefix ending at xᵢ₋₁. Allow level, type, explicit dictionary and value
parameters in declaration telescopes, respecting SCHEMA-020 order.
A value index must have a checked value type. A dictionary parameter
may refer to an earlier declaration and earlier parameters. Its identity
is part of every subsequent index that mentions it. A result universe
may refer only to bound levels. Retain the universe successor and
overflow checks of SCHEMA-021.

For an application in Γ start with the empty substitution σ. At each
position check Γ ⊢ aᵢ : Bᵢ[σ] using its exact kind, level and domain.
Extend σ by xᵢ ↦ aᵢ only after the check. Carry earlier range, membership
and refinement obligations in order. Discharge them in the original
scope. Require exact arity. Under another binder weaken each image
before extending σ by the new local variable. Reject capturing or
escaping references even when all representations coincide.

A family literal checked at Δ must produce a value type in its stated
universe for every admissible assignment. A saturated literal application
reduces by simultaneous substitution. A rigid family application retains
the family slot and the complete typed argument list. A dictionary field
type is instantiated at the entire parameter substitution before checking
the supplied field. Project only on the supplied record or on the same
rigid dictionary slot. Retain the nominal declaration, its parameter
telescope, every argument, field order and actual field values.

Use SCHEMA-024 conversion component by component. Congruence requires
the same head and all arguments at their respective types. An equation
of projected scalar values alone cannot identify two dictionaries or
supply transport between fibers. Require an explicit existing transport
where available. Reject unsupported transport. Preserve acyclic
declarations, saturated substitution, work budgets and fail-closed
depth limits. Introduce no recursive type equation or induction rule.

## Proof, evidence and trust

For every assignment of the telescope prefix interpret the next slot
in its instantiated domain. Induct on the prefix to prove simultaneous
substitution preserves typing and interpretation. Prove weakening,
conversion, projection, exact universe preservation and specialization
under dependent binders in Rocq before enabling replay. A rigid family
ranges over all admissible families. Replacing it by a constant or
checking it at selected indices loses that quantifier.

A future implementation needs a versioned typed certificate containing
the complete declaration and ordered argument trees. Reconstruct the
substitution and every side goal independently on import and replay.
Bind identities, cache entries and interfaces to the declaration
closure, semantics, trust profile and format. Refuse unknown versions
and incomplete dependencies. Keep [RFC 0050](0050-typed-law-replay.md)
replay restrictions. This expands the typed correspondence checks.
No new primitive kernel rule, trusted instance resolver or upstream
axiom is proposed. If existing rules cannot prove a reduction, withhold
support until a separate soundness argument is approved.

## Runtime semantics, erasure and compatibility

All new forms occur inside mathematical declarations and erase with
them. No object, lookup, runtime check or symbol is generated. Ordinary
C++ parsing, templates, overload resolution, constant evaluation, the
standard library, exceptions, FFI and ABI remain with the existing
toolchain in every supported C++ mode.

## Diagnostics and testing

Report the declaration, argument ordinal, expected kind, substituted
domain and actual argument at the original span. Distinguish formation
failures from unresolved domain proofs and rejected artifacts.

* Check both examples, a closed family literal and a reordered use
  through a second translation unit. Require an actual dependency edge.
* Mutate the arity, argument order, level successor, binder index and
  instance independently. Include two dictionaries of the same type
  with different operations, a stale dependent bound, a forward
  reference, a captured local and a recursive declaration.
* Change one argument in serialized evidence and repeat with a resealed
  interface. Compare native and extracted replay, check erasure and ABI,
  and bound memory and work on nested applications.

## Alternatives, costs and open questions

Currying changes the current saturation rule and needs an intermediate
family type. Encoding the list as a value pair cannot carry a universe
or a static dictionary. Ordered application keeps these distinctions
but makes dependency identity and substitution more expensive. Measure
shared declaration storage and cache invalidation before acceptance.

Should signatures additionally accept higher-order family indices?
Should a later design provide transport over arbitrary fibers? Both
remain excluded from this draft.
