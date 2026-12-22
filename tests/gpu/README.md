# Supplementary GPU tests for CPPL development

The `gpu` preset builds a local test executable. No compiler, installed
library, user program, proof checker or release gate consumes its output.
GPU code evaluates bounded models. Only the CPU calls the production kernel.
Keep running the existing CPU tests and formal checks.

## Build and run

Use the usual development toolchain. On Linux, add Vulkan headers, the
loader, a vendor driver and `glslangValidator`. CMake compiles the GLSL
to SPIR-V and embeds it. AMD, NVIDIA and Intel adapters need shaderInt64,
coherent host-visible storage, a compute queue with timestamps and groups
of 64 lanes. On Apple Silicon use Xcode with the macOS 15 SDK or newer.
Metal compiles embedded MSL at runtime on Apple family 7 or later with
shared memory. No shader file is loaded from the working directory.
Both backends require a little-endian host with IEEE binary32 and binary64,
round-to-nearest-even, and native compiler support for 128-bit integers
including division. The developer option `CPPL_BUILD_GPU_TESTS` defaults
to OFF. Ordinary configurations do no GPU dependency discovery.

```sh
cmake --preset gpu
cmake --build --preset gpu
cmake --build build/gpu --target gpu-devices
ctest --preset gpu
cmake --build build/gpu --target gpu-check
cmake --build build/gpu --target gpu-validate
cmake --build build/gpu --target gpu-stress
cmake --build build/gpu --target gpu-bench
```

- `check` compares every GPU result to the independent host oracle.
- `validate` also runs the corresponding production CPU operations on the
  same cases and checks those against the oracle. CTest includes this
  run, an uneven final group, argument and memory-limit rejection, and
  CPU tests for corrupted records, duplicates, missing completions and
  interruption with two queued batches.
- `stress` expands each corpus 32 times except the already exhaustive ring.
  Use `--profile stress` on `bench` or `validate` for exactly that schedule.
- `bench` compares the same integer model compiled for the CPU and GPU.
  The CPU uses `cppl::testing::for_each_index`. Both sides generate the
  same inputs and check every record against the same independent oracle.
  A model speedup measures additional differential coverage. It says
  nothing about how fast the production kernel or Rocq runs.

For a reproducible comparison, fix the thread count, device, seed and batch.
Repeat on an idle machine and keep both the cold and warm numbers.

```sh
CPPL_TEST_JOBS=8 bash tests/support/bounded.sh build/gpu/bin/cppl_gpu_tests bench --profile stress --device 0 --batch 65536 --memory-mib 128 --seed 13249961062380153451
bash tests/support/bounded.sh build/gpu/bin/cppl_gpu_tests validate --workload wide --cases 200441
bash tests/support/bounded.sh build/gpu/bin/cppl_gpu_tests replay --workload binary64 --id 998 --seed 35
```

`devices` lists zero-based device indices. Automatic Vulkan selection
prefers discrete GPUs and excludes CPU implementations. Explicit selection
allows a software device for correctness testing. Missing support or a
failed dispatch exits nonzero. No fallback counts unexecuted work as done.
`replay` needs no GPU device. It prints the operands and the oracle, CPU
kernel and CPU model answers as hexadecimal words. A discrepancy prints
the command and observed words. A successful CPU replay only establishes
agreement on the host.

## Coverage

A case is one record, with multiple exact outputs. IDs start at zero per
workload. An optional `--cases N` selects the first N records per selected
workload (1 through 67,108,864). The fixed edge prefixes are seed independent
for the tested operand pairs. Samples use counter-based draws, so changing
batch or thread counts never changes a case. These are additional corpora,
with the original tests' edge products and separately seeded samples.

| Workload | Default cases | Checks |
| --- | ---: | --- |
| integer | 165,000 | All signed and unsigned 8-bit pairs, then edges and samples through 64 bits. Wrapping sum, difference and product, three representability flags, total quotient, remainder and order. |
| wide | 200,441 | The 21 by 21 signed 128-bit edge product from `native_wide_division.cpp` and mixed 64/128-bit pairs. Both limbs of quotient and remainder. Zero divisors and minimum divided by −1 return an invalid flag without native division. |
| binary32, binary64 | 150,400 each | Signed edge products, cancellation and seeded bit patterns. Add, subtract, multiply, divide, negate, eight predicates, truncate modulo 2⁶⁴, convert between formats and round signed 128-bit integers. |
| ring | 65,536 | All 4-bit coefficients a, b, c and thresholds t. Substitute z = x + a·y into (z+b)(z−c), compare its expansion at every 4-bit x,y and return all 256 predicate bits for the result below t. The domain repeats after 65,536 cases. |
| certificate | 65,536 | Two ordered Farkas rows x−a ≤ 0 and b−x ≤ 0. Check the weighted residual and contradiction condition including zero and unequal weights. Count all u8 counterexamples. |

The CPU references use host arithmetic, `host_float.hpp`, rotations of
truth tables and interval counts. The optional kernel run uses literal
normalization, wide division, floating primitives, substitution followed
by normalization, and `refutes` for the two-row system. No GPU answer
enters those APIs. The float model uses integer significands, sticky bits,
ties-to-even and canonical NaNs. It requires no device floating-point mode.

## Reading the numbers

Two slots overlap CPU oracle work with asynchronous dispatch. Each slot
is cleared before reuse. An atomic visit count, completion tag, input echo
and all nine result words must match. Completed counts records with one
visit and the expected tag, including any with a wrong value. Failed counts
rejected records. Incomplete counts unconfirmed records, so a missing tag
contributes to both failed and incomplete. Unsupported counts undispatched
cases rejected for lack of capability or memory. Only full matching
coverage succeeds.

`--batch` accepts 1 through 1,048,576 records. `--memory-mib` accepts
1 through 1024 MiB and bounds the combined working buffers, reserving room
for CPU staging even on a direct mapping. It excludes driver internals,
executable code, thread stacks and kernel temporaries. The report shows
the host buffer bound and actual device buffer allocations. Cached Vulkan
mappings and Metal shared storage allow direct generation and inspection.
`mapped_copy_ms` measures explicit bulk copies on uncached mappings.
Zero means no explicit copy. Device timestamps include shader memory
traffic. `fill_ms` and `compare_ms` include host writes and reads.
These phases can overlap. `gpu_wall_ms` includes the oracle and result
checks. Cold totals include setup and teardown. End-to-end time includes
the CPU comparison when selected.

Small runs can be dominated by startup. Integer and two-row cases can be
faster on CPU. They remain in this opt-in suite for exhaustive cross-device
coverage of wrapping, overflow, invalid weights and witness counts. Use
`--workload wide`, `binary32`, `binary64` or `ring` to focus on heavier
models. No existing CPU test is redirected to a device.
