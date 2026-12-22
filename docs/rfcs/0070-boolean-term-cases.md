# RFC 0070 — The cases of a Boolean term in a typed Law

## Status and scope

Accepted for C++L 1.2.0. SPEC SCHEMA-095 states the rule. No syntax
changes. Nothing in the trusted reader of typed evidence, in its Rocq
model or under `kernel/` changes, and no axiom, trusted Law, edge or
trusted step is added: the compiler derives the case analysis from claims
that the existing reader and the kernel already check (SCHEMA-007,
SCHEMA-070, SCHEMA-089, SCHEMA-091).

## Motivation

The reader splits a binder of type `bool` into `true` and `false`
(SCHEMA-007), so a Law over a `bool` parameter is proven from its two
cases without a body:

```cpp
law split(@Fn<bool, @Prop> P, bool b) expects (P(true), P(false)) proves (P(b));
```

A truth value that is no binder had no cases. A call of a function
parameter, a read of a `@Seq<bool>`, a member or a `match` of type
`bool` is an opaque value of the structural reading, and the same
statement at such a term was refused:

```cpp
law applied(@Type A, @Fn<bool, @Prop> P, @Fn<A, bool> f, A x)
    expects (P(true), P(false)) proves (P(f(x)));
```

The written form `cases f(x) { true => { ... } false => { ... } }`
(SCHEMA-083) already states the exhaustiveness of such a term as the
instance of `forall(bool v){ v == true || v == false }`, but it relied on
the automation finding that instance, which it does only at the terms it
collects.

## Design

Nothing new is read. The statement is generalized over the term, and the
generalization is a Law about a `bool` binder, which the reader splits.

For a sequent with goal `G`, written premises `H1 ... Hn` and a Boolean
term `t`, let `v` be a fresh variable and `X'` be `X` with `v` in place
of every occurrence of `t` that no binder of a variable of `t` encloses.
The generalization is

```text
forall(bool v){ Hi1' ==> ... ==> Hik' ==> G' }
```

where `Hi1 ... Hik` are, in order, the written premises that mention
`t`. It is claimed in the same sequent, with every premise still in
force. Its proof is the one any claim gets: the reader introduces `v`,
splits it into `true` and `false` and the kernel checks both cases. The
sequent itself is then closed as `exact c(t);` closes it for a fact `c`
that states the generalization (SCHEMA-091): the automation proves `G`
from the facts and `c`, or an `instance` claim states `c` at `t` and a
further claim proves `G` from that instance and the premises `Hij`,
which are its antecedents (PROOF-016). The Law's own claim is the cut
over these claims (SCHEMA-070).

A Boolean term is a call, a read, a member, a choice or a `match` that
stands in the goal or in a written premise outside every binder of that
proposition, after the leading binders of the goal are introduced, and
that the reader types `bool` in the sequent. A name is none: a variable
of type `bool` is a binder, which the reader splits itself, and `true`
and `false` are values.

The compiler tries this only for a Law without a written proof, after the
direct reading and the cases of an inductive parameter (SCHEMA-007,
SCHEMA-090) left it unproven. It reads the first sixteen distinct
candidate terms of the sequent, innermost first, the goal before the
premises, and tries at most four Boolean terms among them. A
generalization that the automation does not prove is tried once more by
this rule, so two independent terms get their four cases. A claim that
the scalar reading leaves to the kernel is proven while the term is
tried. A term that leads to no proof leaves no claim behind, and the Law
is then refused by the reason of its first reading.

In a body, `cases t { ... }` on a Boolean term keeps its claims
(SCHEMA-083). Where the closing claim is not proven, the exhaustiveness
claim is stated at `t` by `instance` (SCHEMA-091) and the closing claim
is made again from that disjunction and the arms.

## Soundness

No claim is trusted. The generalization is a typed claim that the reader
reduces and the kernel proves; the instance is the `instance` edge, whose
soundness is `premise_instance` (`formal/rocq/TypedLawReplay.v`); the
closing claims are ordinary claims, and the Law's claim is a `cut` over
lemmas the reader finds among the earlier claims by identity. A wrong
choice of term, a wrong generalization or a wrong instance is therefore a
refused certificate, never an accepted false Law. The substitution that
writes the generalization is the one `rewrite` uses (SCHEMA-080); whether
its result is the instance is decided by the reader, which compares the
instance it computes with the goal it reads.

The cases of a term decide no proposition. `p(x) || !p(x)` for a
predicate `p` stays unproven beside a premise `holds(d(x)) ==> p(x)`:
the case `false` gives no fact about `p(x)`.

## Alternatives

A reader rule that splits a term of type `bool` in place would need a
soundness theorem of its own and a new edge. The generalization reaches
the same cases through the binder split that is already proven
(`Cases::specialize`, SCHEMA-007) and the instance edge.

Splitting every Boolean term eagerly would double the size of every
claim per term. The cases are tried only after the direct reading
failed, one term at a time.

## Limits

Four terms per sequent and one nested generalization bound the search.
A term under a binder of the goal or of a premise is not generalized: it
names a different value for each value of the binder. A Law whose proof
needs the cases of more than two independent terms, or of a term under a
binder, writes them (`cases`, SCHEMA-083, or a binding of the
generalization and `exact`).
