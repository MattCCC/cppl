# Cookbook

Where the [developer guide](DEVELOPER_GUIDE.md) shows how to do a common task. Read
the guide of the release you use; [`STATUS.md`](STATUS.md) says what it implements.

| I want to | Read |
| --- | --- |
| give a function a contract | [2. Verified functions](DEVELOPER_GUIDE.md#2-verified-functions), [19.1. Public API contract](DEVELOPER_GUIDE.md#191-public-api-contract-with-a-source-implementation) |
| speak of a value before the call | [3. `result`, `old` and normal post-state](DEVELOPER_GUIDE.md#3-result-old-and-normal-post-state) |
| state a fact once and use it in many proofs | [4. Laws](DEVELOPER_GUIDE.md#4-laws), [19.3. Law with an explicit proof](DEVELOPER_GUIDE.md#193-law-with-an-explicit-proof) |
| prove a function commutes, is monotone, round-trips or matches another implementation | [4.3. Standard property Laws](DEVELOPER_GUIDE.md#43-standard-property-laws) |
| put a constraint into a type | [6. Refinement types](DEVELOPER_GUIDE.md#6-refinement-types), [19.2. Runtime value into a refinement](DEVELOPER_GUIDE.md#192-runtime-value-into-a-refinement) |
| verify a loop | [11. Invariants and termination](DEVELOPER_GUIDE.md#11-invariants-and-termination), [19.5. Loop with ghost state](DEVELOPER_GUIDE.md#195-loop-with-ghost-state-invariant-and-termination) |
| take input from outside | [13.1. Runtime validation and external input](DEVELOPER_GUIDE.md#131-runtime-validation-and-external-input), [19.6. Crossing from unverified input](DEVELOPER_GUIDE.md#196-crossing-from-unverified-input-into-verified-code) |
| use references and pointers | [13. References, pointers and memory validity](DEVELOPER_GUIDE.md#13-references-pointers-and-memory-validity) |
| use a contract in another source | [15. Organizing C++L code](DEVELOPER_GUIDE.md#15-organizing-cl-code-in-hhpp-and-cpp) |
| add C++L to an existing build | [19.9. Optional verification in an existing build](DEVELOPER_GUIDE.md#199-optional-verification-in-an-existing-build) |
| state what I cannot prove | [12. Trusted and unsafe boundaries](DEVELOPER_GUIDE.md#12-trusted-and-unsafe-boundaries) |
| understand a refusal | [18. Reading diagnostics](DEVELOPER_GUIDE.md#18-reading-diagnostics), [troubleshooting](TROUBLESHOOTING.md) |
| check the proofs again, without the compiler | [19.10. Rechecking a compilation](DEVELOPER_GUIDE.md#1910-rechecking-a-compilation) |

Complete programs to start from: the [examples](../ai/examples/), the
[defects C++L refuses](../ai/showcase/README.md), and the starter projects for
[Make](../ai/starter/README.md) and [CMake](../ai/starter-cmake/README.md).
