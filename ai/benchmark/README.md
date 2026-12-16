# Agent benchmark

A small, repeatable comparison of a coding agent with and without the
[C++L skills](../../skills/README.md). It runs in minutes and complements the
broader manual protocol in [`skills/EVALS.md`](../../skills/EVALS.md).

`cppl-bench` is built with C++L and is not installed. It calls no model itself: you
give it an adapter, a program that asks the model of your choice.

## Run it

The adapter and the programs built from the model's answers run as you. Use a
disposable virtual machine or container without credentials.

```sh
build/dev/bin/cppl-bench --adapter=./my-adapter --model="name and settings" \
    --out=results --repo=. --trials=3 --cppl=build/dev/bin/cppl --allow-execution
```

The adapter takes no arguments. It reads one JSON request from standard input, with
`task`, `model`, `trial`, `prompt`, `immutablePrefix`, `guide` and `skills`, which is
null in the control runs, and writes one answer to standard output within two
minutes:

```json
{"body": "return x + 1u;", "tokens": 120}
```

It must start a new session for every request, keep the model's settings the same,
and not read the tasks' file, which holds their answers. `tokens` may be left out.

## What is measured

Each of the four tasks in [`tasks/cases.json`](tasks/cases.json) is a contract whose
body is missing. Both treatments get the same prompt, contract and developer guide;
one also gets the skills. The order alternates between trials.

An answer passes when all of these hold:

- it is a function body of the few words and operators the tasks need;
- the compiler proves the task's contract, and the proof rests on no assumption and
  is not vacuous;
- the program builds, and its result is right on every input the task tries.

Before the first request, `cppl-bench` judges a known wrong and a known right answer
to each task and stops if either verdict is not the expected one.

The output directory holds every request, answer, proof and program, and
`summary.json` with the totals, the compiler's identity and the SHA-256 of the tasks,
guide and skills. Read it before sharing it.

## What it does not show

Four arithmetic tasks say nothing about migration, review, memory, termination or
programs of several units. Token counts are what the adapter reports. Publish
results with the number of trials, the failures, the compiler and the settings.
