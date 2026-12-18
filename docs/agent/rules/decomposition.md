# 39. Proof decomposition invariants

Proof decomposition is representation-independent. These invariants exist
because each of them, if broken, reintroduces a class of bug the generic design
was chosen to eliminate.

```text
one engine, many providers

    There is exactly one case engine and exactly one product-decomposition
    path. Never add a per-representation case engine, parser, arm grammar,
    exhaustiveness rule or diagnostic path. A provider answers only: which
    states exist, what condition holds in each, which case a label denotes.

no per-representation kernel rule

    No VariantRule, OptionalRule, ExpectedRule, PointerRule, TupleRule or any
    successor. A representation whose states are decidable conditions on
    modeled values needs no rule: conditional elimination already covers it.
    A representation that seems to need one is a design error to escalate,
    not a rule to add.

a product is not a sum

    `decompose` exposes the components a value always has; `cases` chooses
    between states it may be in. A product has one arm and no alternatives,
    and a sum's payloads are never offered as product components. Neither
    statement accepts the other's subject, and neither may be emulated by the
    other: a product modeled as a one-case sum would gain a discriminator and
    a residual it does not have.

the provider never supplies the residual discriminator

    The engine derives it by negating the others. A provider that could state
    the residual condition could widen it and silently absorb a state.

no wildcard, no implicit catch-all

    There is no `_` arm and no internal equivalent. Every state has an arm or
    is discharged by the ordinary proof system. A newly added enumerator,
    alternative or component must break a previously exhaustive proof.

a binding is never a new object

    Bindings are aliases or logical projections onto the existing object. No
    copy, move, conversion, temporary, structured binding or default
    construction may be introduced for a proof binder. Section 11 applies.

a provider states states, nothing more

    A pointer provider states null and non-null and never lifetime,
    provenance, dereferenceability, bounds, initialization, ownership,
    uniqueness or dynamic type. A standard-library provider models public
    semantics and never a library's layout. Section 12 applies.

semantic identity, never spelling

    Recognize a type through its Clang-resolved canonical identity after
    substitution. A user type spelled like a standard one is not that type,
    and a standard type reached through an alias or dependent name is.

zero runtime behavior

    Decomposition is proof-only. Erasure tests belong to every provider, not
    only to the first one. Section 16 applies.

cppl-lsp asks the compiler, never re-derives

    Case labels, binders, residual cases, completion and hover in cppl-lsp
    come from the elaboration result the compiler produced. The editor never
    re-derives a partition, recognizes a type, resolves a label or decides
    exhaustiveness on its own, so it cannot drift from what verification
    accepts. A missing answer is added to the compiler's output, not
    approximated in the server.

facts do not outlive what they describe

    A case fact is about the version of its subject read where the split
    stands. A split in a verified body reads its subject through the one
    storage read, so a later write, aliased write, call effect or loop head
    gives the storage a version no earlier fact mentions. Never give the case
    engine or a provider an invalidation mechanism of its own, and never let a
    split read its subject any other way.

every state keeps its path

    A split on a runtime path verifies the rest of the path once per arm. The
    path walk re-checks that every state has exactly one arm before walking
    any, because a state without one would drop its path unseen by the
    kernel. Never remove that check or move it only into elaboration.

TRUST.md states what is not inferred

    Every provider carries a TRUST.md 19 correspondence block naming its
    states, how exhaustiveness is derived, and what it does not infer. Report
    kernel-rule, axiom, assumption and TCB deltas accurately; do not claim
    zero TCB delta when the value model itself expanded.
```

---

