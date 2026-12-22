# RFC 0065 — Repeated `expects` and `ensures` clauses

## Status and scope

Accepted for C++L 1.2.0. [SPEC §11.5](../SPEC.md#115-clause-cardinality-ordering-and-layout),
CONTRACT-003 and CONTRACT-024, states the rules; GRAMMAR.md 3, 6, 10, 11 and 50
give the syntax. No proof rule, kernel construct, evidence format or
verification result changes: a contract of several clauses is verified exactly
as the contract whose clauses are conjoined with `&&`.

## Motivation

A contract with several independent conditions had to be written as one
clause, `expects (a >= 0 && b > 0)`, and a second clause of the same kind was
refused. Independent conditions read better one per line, and each can then be
located on its own: a caller that fails one precondition is told which.

```cpp
verified int calculate(int a, int b)
    expects (a >= 0)
    expects (b > 0)
    ensures (result >= a)
    ensures (result >= b);
```

## Design

**Syntax.** `expects` and `ensures` may each be written several times;
`invariant`, `proves` and `decreases` stay single. The order is every
`expects`, then `invariant`, then every `ensures` (or the one `proves` of a
Law or proof), then `decreases`. A clause out of order is refused where it
stands, and the diagnostic names the order. The syntax tree is unchanged: a
declaration keeps `std::vector<Clause>` in source order, one entry per clause.

**Meaning.** The clauses of one kind mean their conjunction in source order,
left nested: `ensures (P) ensures (Q) ensures (R)` is `ensures ((P && Q) && R)`.
So clause k is well defined under the earlier clauses of its kind, and every
`ensures` under every `expects`, exactly as the right operand of `&&` is
(SPECEXPR-007). A clause's own definedness conditions are part of what it
states, as they are for one clause: a precondition whose division needs a
nonzero divisor owes that divisor to every caller.

**Projection and elaboration.** Every clause is projected into a probe of its
own (`ContractFunctions::further_postcondition_names` after the first
`ensures`; `SpecificationFunction::further_premise_names` after a Law's first
`expects`), read back at its own location, checked at its own location (the
member reads of a constructor or destructor postcondition, the result position
of a void function), and only then conjoined. Preconditions were already one
probe per clause and stay one precondition each.

**Obligations.** A caller owes each precondition as its own obligation, and
the diagnostic of an unproven one names the clause it owes
(`ContractVerification::precondition_locations`, for diagnostics only). The
postcondition is one proposition, the conjunction, proven at every normal
return and supposed after every call, so obligation identities of a contract
written as one clause do not change.

**Readers.** Declaration matching compares what a caller relies on: the
precondition clauses one after another and the postcondition conjunction, so
`expects (A) expects (B)` and `expects (A && B)` are different contracts, as
are the same clauses in another order. Overriding, class Laws, interface text
across translation units, entry values and erasure read the elaborated
contract and therefore every clause. A mathematical Law appends the premises
of each `expects` clause after those of the clauses before it.

## Alternatives

Keeping one clause per kind forces long conjunctions and loses the location of
the failing condition. Treating repeated clauses as separate postcondition
obligations would duplicate every return-path obligation and the composition
of path proofs without adding a theorem; the conjunction is the contract.

## Limits

The formal refinement snapshot names one exit probe and one premise probe per
row, so a contract of several `ensures` clauses and a Law of several `expects`
clauses have no row there, as a contract with an `invariant` has none.
A failing postcondition is reported at the return path and at the function,
with the whole conjunction in its `to prove` note.
