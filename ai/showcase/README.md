# Bugs C++L refuses

Four small functions with a classic defect, written for this page. Each comes as
ordinary C++ that compiles (`-plain`), as C++L that states what the function
promises and is refused (`-refused`), and as C++L that keeps the promise (`-fixed`).

| Function | The defect | What the fix does |
| --- | --- | --- |
| `withdraw` | an amount above the balance wraps around | requires `amount <= balance` |
| `division` | the divisor can be zero | requires `y != 0u` |
| `addition` | `x + 1` can overflow | requires `x` below 100 |
| `clamp` | the upper bound is never applied | applies it |

```sh
clang++ -std=c++20 -fsyntax-only ai/showcase/withdraw-plain.cpp   # no complaint
cppl explain -std=c++20 ai/showcase/withdraw-refused.cpp          # why it is refused
cppl prove -std=c++20 ai/showcase/withdraw-fixed.cpp              # PROVEN
```

A precondition moves the duty to the caller: C++L checks it in verified callers, and
ordinary C++ that calls the function has to check it itself.

`ai/check-examples.sh` checks every file here. The faulty functions are never run.
