## Contracts and runtime code

| Construct | Where to use it | Meaning |
| --- | --- | --- |
| [`verified`](/docs/language/verified/) | Function or supported member | Request checking of the supported body and obligations |
| [`expects`](/docs/language/expects/) | Function, law | Premise or caller requirement |
| [`ensures`](/docs/language/ensures/) | Function | Normal-return postcondition |
| `result` | Value-returning postcondition | Returned value |
| [`old(e)`](/docs/language/old/) | Supported postcondition | Entry-state value of an expression |
| [`pure`](/docs/language/pure/) | Supported function | Function with modeled purity for reasoning |

```cpp
verified unsigned identity(unsigned x)
    ensures (result == x)
{
    return x;
}
```

The body remains native C++. A contract is not an implicit runtime guard.

## Proof commands

| Construct | Purpose |
| --- | --- |
| [`law`](/docs/language/law/), `proves` | State a proposition |
| [`proof`](/docs/language/proof/) | Supply written evidence |
| [`refl`](/docs/language/refl/) | Close an appropriate reflexive/definitionally equal goal |
| [`exact`](/docs/language/exact/) | Supply matching checked evidence |
| [`apply`](/docs/language/apply/) | Use a lemma and discharge its required premises |
| [`assume`](/docs/language/assume/) | Name a premise already provided by the proof context |
| [`rewrite`](/docs/language/rewrite/) | Transform the goal using equality evidence |
| [`let`](/docs/language/let/) | Name an intermediate proposition, stated or inferred from evidence, or a mathematical value |
| [`induction`](/docs/language/induction/) | Reason using a supported induction principle |
| [`cases`](/docs/language/cases/), `omit` | Split proof cases; justify omitted cases |
| [`decompose`](/docs/language/decompose/) | Expose supported product components |

The commands are proof-level forms, not ordinary C++ statements. `assume` is not a general way to insert an unproved axiom.

## Logic, state and types

| Construct | Purpose |
| --- | --- |
| [`Eq<T>(a,b)`](/docs/language/eq/) | Formal equality |
| [`forall`](/docs/language/forall/), [`exists`](/docs/language/exists/) | Universal and existential quantification |
| [`&&`, `\|\|`, `==>`, `<==>`](/docs/language/connectives/) | Logical composition in supported propositions |
| [`ghost`](/docs/language/ghost/) | Record proof-only state inside a verified body |
| [`invariant`](/docs/language/invariant/) | State a fact preserved by a loop |
| [`decreases`](/docs/language/decreases/) | State a well-founded descending measure |
| [`type ... where (self ...)`](/docs/language/type/) | Refine a base C++ type with a predicate |
| [`@Z`, `@N`](/docs/language/mathematical-integers/) | Exact proof-only integers and naturals |
| [`validate<R>(e)`](/docs/language/validate/) | Explicit runtime validation of a refinement |

## Memory and trust

`readable(p)` and `writable(p)` are [memory capabilities](/docs/language/capabilities/), not dynamic checks. A capability for an optional output pointer must only be available on a route that establishes the pointer is non-null; see [nullable capabilities](/docs/language/nullable-capabilities/).

A [`trusted law`](/docs/language/trusted-law/) adds an explicit assumption, and an [`unsafe`](/docs/language/unsafe/) boundary identifies code whose stronger guarantees are not established. These are not proof shortcuts. Always inspect the trust report.

## Useful local commands

```sh
cppl --cppl-version
cppl -std=c++20 -c example.cpp -o example.o
```

These commands assume a supported installation. The compiler's current supported modes and exact CLI are described in [installation](/docs/install/) and [implementation status](/docs/status/). Use the [language handbook](/docs/language/) for complete examples rather than treating isolated syntax snippets as complete programs.
