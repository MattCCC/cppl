# Welcome to CPPL

Learn how to add mathematical guarantees to C++ without rewriting your application or introducing a new runtime.

CPPL is formal verification through mathematics, proofs and laws. Starting with C++. Built for multiple programming languages. Today it supports one language: C++L (C++ with Laws), its C++ language extension. Support for other languages is a long-term architectural direction, not a current feature.

## Why another way to write C++?

A test can tell you that a function worked for the inputs you chose. A proof can establish a particular property for every input covered by its assumptions. C++L adds that second option to familiar C++ code. You still write normal function bodies and use the native toolchain.

Imagine a shop that limits an order to ten units of a product. You can state the quantity limit directly in the function:

```cpp
verified unsigned clamp(unsigned x)
    ensures (result <= 10u)
{
    if (x <= 10u)
        return x;
    return 10u;
}
```

The function returns the requested quantity if it is at most ten, otherwise it returns ten. The compiler must establish that both return paths respect the bound. The same idea applies to prices, quantities and array indices.

[Explore this idea in the playground](/playground/#verified) or [read about contracts](/docs/language/verified/).

## How C++L works

1. Write ordinary C++ and mark the functions you want to verify.
2. Describe the promises those functions must keep.
3. The compiler produces proof obligations; checked evidence must discharge them.
4. Proof-only information is erased before ordinary native compilation. Explicit runtime validations, when requested, remain.

A failed proof is different from a failed test: the verifier cannot establish the promise. That may be caused by a real bug, missing assumptions or a construct the implementation does not yet support.

## Your next steps

- [Install the compiler](/docs/install/) and run your first verified function.
- [Learn the language construct by construct](/docs/language/), from `expects` and `ensures` to `let` and `ghost`.
- [Check supported platforms and language features](/docs/compatibility/) before integrating C++L into a project.
- [Understand the current limits](/docs/status/): keep your tests and reviews. C++L is not yet a sole production-assurance solution.

No background in formal logic is required to start. Learn the mathematical details only as you need them.
