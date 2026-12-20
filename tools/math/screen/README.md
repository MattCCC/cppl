# Batched counterexample search

This optional Linux tool screens the restricted C++L declarations emitted
by discovery. It never writes a Law, an admission decision or proof
evidence. Only the C++L proof driver and independent checker can validate
the original goal.

Start with an existing discovery replay and a writable scratch directory.
Both paths use the [C++20 importer](../IMPORT.md). The CPU path also needs
a C17 compiler. OpenMP is optional. The GPU path
uses OpenCL 1.2, a GPU device and the OpenCL ICD loader. No accelerator or
OpenCL package is needed for normal library verification.

```sh
export LC_ALL=C
screen=$(bash tools/math/screen.sh "$REPLAY/../candidates" tmp cpu 14)
review=$(bash tools/math/screen-review.sh "$REPLAY" "$screen")
wc -l "$review/shortlist.tsv"
```

For GPU work, use the system OpenCL headers or set
`CPPL_MATH_OPENCL_HEADERS` to an absolute directory containing `CL/cl.h`.
The benchmark used [Khronos OpenCL-Headers](https://github.com/KhronosGroup/OpenCL-Headers/tree/4ea6df132107e3b4b9407f903204b5522fdffcd6)
at revision `4ea6df132107e3b4b9407f903204b5522fdffcd6`. No header from
that repository is distributed here. Check a device with `compare` first.
It runs both paths and requires byte-identical flags and witness indices.
Use `gpu` for repeated large searches on a validated setup.

```sh
bash tools/math/check-screen.sh tmp compare
screen=$(bash tools/math/screen.sh "$REPLAY/../candidates" tmp compare 18)
review=$(bash tools/math/screen-review.sh "$REPLAY" "$screen")
```

The first GPU reported by the OpenCL loader is used. The program validates
dimensions, register references and shift bounds before launching any
kernel. Each launch covers up to 32,768 programs. The search uses a fixed
interpreter. It never compiles source derived from theorem text.

## Interpreting results

The final argument is a per-declaration bit budget from 8 to 18.
Booleans take one bit each. Remaining bits are shared equally by numeric
binders, capped at 14 bits each. Naturals start at zero and integer grids
are centered around zero. Results use the original source and ID.
The audit files preserve unsupported IDs and distinguish the following outcomes.

| Status | Meaning |
| --- | --- |
| counterexample | An assignment satisfied the premises and falsified the conclusion in the sampled model. Check the printed assignment independently. |
| no-witness | No fully defined, satisfying case was seen. |
| unwitnessed-guard | At least one guard lacked a case where dropping it alone made the conclusion false. |
| sampled | At least one satisfying case and evidence of the need for each guard were seen on this grid. |
| unsupported | The decoder recorded the reason and left the declaration to the usual review path. |

The fifth field is the mask of unwitnessed conjuncts, with bit zero for
the first one. The final field distinguishes partial evaluation from a
complete **finite grid**. Intermediate magnitudes above 32,000, zero
divisors and negative natural results are unknown. Signed division and
remainder follow CXXTYPE-011. Natural conversions and subtraction follow
CXXTYPE-012. Conditional and logical operators mask unused arms.
The search cannot certify satisfiability in general, prove redundancy
or establish universal validity. CPU/GPU agreement tests the execution
paths of a shared evaluator. The regression fixtures also check known
answers, including a deliberately lost guard.

The review command checks the input and result digests and complete
candidate accounting. It applies the normal shortlist to both renderings.
Only then does it rank successful scalar translations for review.
`decisions` records conservatively skipped variants. Ranking compares
shapes across carriers and simplifies Boolean and lattice expressions.
It never rewrites the original proposition. Review the exact premises,
definedness and original source before choosing any IDs for `select.sh`.

## Measurement

On the 13,522 candidate snapshot using the decoder at `db6d9f4e`, 7,579
scalar declarations fit the interpreter. At 18 bits they gave
1,343,380,166 assignments.

Compare CPU and OpenCL runs on the same input. Include OpenCL setup,
kernel compilation and transfers in the search time. Record whether the
driver cache was warm. Measure parsing, C compilation, ranking, proof
reconstruction and kernel replay separately. Short runs can be faster
on the CPU.
