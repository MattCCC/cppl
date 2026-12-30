# Local CI

Every check GitHub runs can be run here first.

The build system is the single source of truth. GitHub Actions is one consumer
of it, not its definition:

```
                    CMake / CTest
                         |
                  CMakePresets.json
                   /              \
           local execution     GitHub Actions
```

A workflow job provisions a runner, installs a compiler, and then calls the
same preset a developer calls. There is no second build configuration.

## Release performance evidence (1.2.0)

Build the tagged 1.1.0 baseline and the candidate commit with the same release
configuration, compiler/toolchain, target, machine and environment. Record
both complete commit SHAs, toolchain versions, configuration, available memory,
CPU/power settings and any project dependency revisions. Run on an otherwise
idle Linux machine, with no simultaneous sanitizer or benchmark process.

For an equal-work comparison, freeze a manifest (one standalone `.cpp` path
per line, relative to the manifest or absolute) of positive fixtures that both
versions can verify. Include arithmetic, refinement, calls, loops, templates,
classes and representative larger translation units. Store the manifest and
source/dependency revisions with the evidence. Keep candidate-only cases and
baseline refusals in a separate coverage record; do not quietly discard them
from release review. A failed or unsupported sample is not a fast compile.

Run the paired measurement in a fresh directory, for example:

```sh
cmake -DCPPL_BASELINE=/absolute/baseline/bin/cppl \
  -DCPPL_CANDIDATE=/absolute/candidate/bin/cppl \
  -DCPPL_BASELINE_REV=<full-baseline-commit> \
  -DCPPL_CANDIDATE_REV=<full-candidate-commit> \
  -DCPPL_BENCH_MANIFEST=/absolute/common-fixtures.txt \
  -DCPPL_BENCH_OUTPUT=/absolute/new-measurement-directory \
  -P tools/ci/MeasureVerification.cmake
```

Replace the two commit placeholders before invoking the shell. The runner
compiles each source to an object, with its trust report, in C++17, C++20,
C++23 and C++26, three times per compiler by default. It alternates compiler order per
case/repetition and uses a fresh working directory per sample. Raw wall time
and maximum resident set size in KiB are recorded by GNU time; this is the
largest reported process RSS, not simultaneous aggregate memory and not time
spent exclusively in proof checking. No cache-hit performance claim is made:
record the cache/environment configuration and use identical settings for both
builds. Preserve `metadata.txt`, `sources.tsv`, `samples.tsv` and every sample's
logs. Inspect trust reports to confirm the same verified claims and absence of
new trust assumptions before comparing successful samples. Record median and
range per case/standard, the sum of case medians for elapsed time, and the
largest sample RSS; retain raw samples and investigate every material change.

Separately run each release's entire CTest suite under its own documented
release test configuration, sequentially with the same job count, capturing
elapsed time and GNU time RSS, test inventory and outcomes. Those totals give
release-scale context, not equal-work performance when the inventories differ.
For each external validated project, repeat its own clean configure/build with
both compilers and the same project revision, dependencies, flags and job count;
record the build commands, trust reports, results and wall/RSS measurements.
Keep distinct measurements for configuration, build, and any separate tests.

This method produces release evidence, not a proof of runtime correspondence
or a passing release gate. The roadmap remains open until actual baseline and
candidate measurements, external project records and review of regressions
exist for the release commit.

---

# 1. Everyday commands

| Command | What it does | When |
| --- | --- | --- |
| `make check` | Formatting, changed-file lint, build, tests. Incremental. | After an edit |
| `make ci` | The native CI profile for this host, from a clean tree | Before a push |
| `make ci-full` | Every CI environment available on this machine | Before a large push |

`make check` is the fast loop and is meant to stay that way. It reuses the
`dev` build tree and lints only what changed against `BASE_REF`: by default the
branch's upstream, so what is not pushed yet, or `main` when it has none. It does
not rebuild from scratch and does not run whole-repository static analysis; those
belong to `make ci`. Run it before pushing a branch: pushed commits are linted next
by `make lint` or by CI on the way to `main`.

Use `make check-full` for the `check` set with whole-repository lint.

## Fast tiers

| Command | What it does | When |
| --- | --- | --- |
| `make ci-fast` | Rebuilds and tests only what the diff reaches; Rocq quick tier (`-vos`, `-vok` of changed modules) | After each change |
| `make ci-affected` | As `ci-fast`, plus full `.vo` of the affected Rocq modules, the assumption audit and native kernel gates when affected | After finishing a module |

These tiers run part of the gates early. They replace none of them. `make check`,
`make ci`, `make coq`, `make ci-native-kernel` and `make ci-formal` still run
in full before integration and release, and only they establish a result. A
fast tier that passes says only that the checks it selected passed.

`tools/ci/affected.sh` reads the changed files from git against `BASE_REF`,
defaulting as `lint-changed` does, plus the work tree and untracked files.
`FILES="a b"` names the files instead. Every selection then comes from what
the tools already record:

- **Build.** Ninja's graph (`ninja -t query`) and the header dependencies the
  compiler reported (`ninja -t deps`) give every build output a changed file
  reaches. Only those outputs, and the binaries the selected tests run, are
  rebuilt. The build runs in the existing tree (`build/dev`) through ccache when
  CMake found it (`CPPL_USE_CCACHE`), and nothing is cleaned.
- **Tests.** A test is selected when its CTest command or environment names a
  changed file or a rebuilt output, or when a source file in its command names a
  changed file. `ci-affected` also selects a test when a changed file lies under
  a directory its command names, such as the fixture directory. The tests that
  failed in the last run (`LastTestsFailed.log`) are selected again. CTest starts
  them first, since its cost data schedules the last failures ahead of the rest;
  `--schedule-random` would undo that, so it is not used. Changed files that
  neither the build graph nor any test command names are listed as left to the
  full gates: documentation, CMake code, and files a test finds by itself.
- **Rocq.** The dependency graph `rocq dep` wrote for the last Rocq build in
  `COQ_BUILD_DIR` gives the modules that import a changed one. A change under
  `kernel/`, `tests/kernel/` or `tools/formal/` also selects the modules
  `tools/formal/check.sh` generates.
- **Rocq quick tier (both tiers).** Rocq's quick compilation runs through the
  Makefile `rocq makefile` writes. It builds `-vos` of the affected modules,
  which skips opaque proof bodies, then `-vok` of the changed modules only. It
  runs in `build/formal-quick` (`CPPL_COQ_QUICK_DIR`), so no `.vos` reaches a
  directory a gate reads. `check.sh`, `ci-formal` and `ci-formal-full` still
  accept full `.vo` objects only (`tools/formal/README.md`).
- **Full `.vo` (`ci-affected` only).** Each affected module that no other
  affected module imports is compiled with `check.sh --module`, which brings its
  dependency closure. The content-addressed keys of `rocq-build-module.sh` (the
  source, the dependencies' keys and object hashes, and the toolchain
  fingerprint) leave every module whose inputs are unchanged alone. Objects are
  restored from `COQ_CACHE_DIR` when they are not in the build directory. When
  `Audit` is affected, or when there is no graph yet, the full incremental
  `check.sh` runs instead, assumption audit included, as `make coq` does.
- **Native gates (`ci-affected` only).** The native kernel gates
  (`tools/formal/verify_native_kernel.sh`) run when two things hold: the diff
  touches the kernel, the `Native*` model or the native tools, and the digest of
  `tools/formal/native_tree.sh` differs from the one their last passing
  evidence records. These gates take far longer than the rest of the tier.

`SCOPE=cxx` or `SCOPE=formal` runs one side only. The Rocq side needs the pinned
toolchain (see Rocq toolchain below). Where it is missing and Rocq modules are
affected, the run fails and names both scopes, rather than passing unchecked.
Run `make ci-fast SCOPE=formal` where Rocq is installed, for example in a
`cppl-ci-linux-rocq` container with the checkout mounted. `DRY_RUN=1` prints the
selection and builds nothing.

Worktrees can share proof objects: point `COQ_CACHE_DIR` at one absolute
directory. Entries are content-addressed and published atomically, so
concurrent builds do not collide. ccache uses one cache per user by default.

A one-file change relinks every executable that depends on it, most of the
test binaries among them, so an incremental build is mostly linking. On Linux
the executables are therefore linked with LLVM's lld wherever the compiler
driver can find it (`cmake/Linker.cmake`): Clang finds `ld.lld` beside itself,
GCC on the `PATH`. It is probed at configure time, the banner names the linker
chosen, and a toolchain without lld keeps its default linker. lld reads the
same options GNU ld does, so the hardening `architecture_hardening` reads back
is unchanged. `-DCPPL_LINK_WITH_LLD=OFF` keeps the default linker. macOS and
Windows keep their platform linkers.

The compiler records the digest of its own executable in every verification
interface and trust report it writes, so each such compile reads that
executable once. On Linux a build with debug information therefore keeps it
beside the object files (`-gsplit-dwarf`, `cmake/DebugInformation.cmake`): an
executable that held it would be some fifty times larger, and a compile of a
tenth of a second would take several. Debuggers and symbolizers find the
information where it is, the banner says where it was put, and
`-DCPPL_SPLIT_DEBUG_INFO=OFF` links it into the executables. macOS and Windows
executables never held it. GCC leaves an index of every name in the executable
at its full debug level, so the `ci-linux-*` presets and the sanitizer `ci-*`
presets build at the level a backtrace needs (`-g1`): function names and line
numbers, which is what a failing CI run reports.

Lint covers headers as well as source files. Each header is in the compilation
database as a unit of its own, compiled with its owning component's flags, so
`misc-include-cleaner` holds it to the includes it states: it must compile
without its includers' help and directly include what it uses. `lint-changed`
therefore analyzes a changed header directly. The policy is in `AGENTS.md` §36.

Every test runs under `tests/support/bounded.sh`, locally and on every runner:
no file a test writes may grow past 1 GiB and no process it starts may use
more than 3600 CPU seconds. A runaway writer is stopped with `SIGXFSZ` and a
spinning process with `SIGXCPU`, so a test that goes wrong fails rather than
filling the disk, and a process left behind by an interrupted run does not keep
going. `make test` runs CTest itself under the same limits, which caps the log
it keeps. Windows has no such limit to set, so there the CTest timeout is the
only bound. That timeout is 600 seconds a test, 2400 under AddressSanitizer or
UndefinedBehaviorSanitizer and 7200 under ThreadSanitizer, since a sanitizer
slows every process it instruments several times over.

One test has bounds of its own. Under AddressSanitizer `e2e_math_library`
proves the whole mathematical library in one unit, about 3950 CPU seconds in
one process where a plain build takes 234, so there it may use 7200 CPU seconds
a process and 7200 seconds in all. A run started through `make`, which bounds
CTest itself, keeps the 3600 seconds for every process.

Under AddressSanitizer every test also runs with a stack of 32 MiB, or what the
hard limit allows. The compiler reads a body by recursion as deep as the body
is long, its limits on a body are set for the 8 MiB a first thread has, and the
sanitizer's frames are several times larger: a body at the limit of 128
statements needs between 8 and 16 MiB there
(`scenario_control_flow_long_straight_body`).

The heaviest script tests run their independent cases side by side through
`tests/support/parallel.sh`: among them the proof evidence of every fixture,
the proof-cache corpus, which deals each group's fixtures into shards with a
cache of their own, and the arithmetic oracle's two language modes. Under CTest
each runs `CPPL_TEST_JOBS` cases at once, and CTest counts as many of its `-j`
slots for it, so `ctest -j N` keeps N processes busy and a runner that runs one
test at a time still runs that test's cases side by side. `CPPL_TEST_JOBS` is
4, one per processor of a hosted runner, where no compile of a fixture takes
2 GB; 3 under AddressSanitizer, where the largest takes 3.2 GB; and 1 under
ThreadSanitizer, where it takes 7 to 9 GB. `-DCPPL_TEST_JOBS=<n>` sets it.
Run by hand, a script runs one case per online processor, or `CPPL_TEST_JOBS`
of them (`CPPL_TEST_JOBS=1` runs them one at a time). A case has its own inputs
and outputs, so this changes only when each case runs: every case still runs,
and the test still fails on the first failing case in the order it names them,
with that case's own messages.

The CI test presets run tests side by side by the same measure: four at a time
(`ci-test-base` in `CMakePresets.json`), three under AddressSanitizer and one
under ThreadSanitizer. The ThreadSanitizer job deals the whole suite into four
shards of every fourth test (`ctest --preset ci-tsan -I <shard>,,4`), each on a
runner of its own, so the suite fits a runner's time one test at a time. Each
job's `timeout-minutes` in `ci.yml` states the projection it leaves room for.

The test scripts, like those under `scripts/`, run under `set -euo pipefail`,
so they never pipe a producer into a consumer that may stop reading early:
`grep -q`, `grep -m`, `head`, `sed` with `q`, `awk` with `exit`, a `read` loop
that breaks, `cmp`. Once such a consumer exits, the producer's next write kills
it with `SIGPIPE`, and pipefail turns a match into a failure, or under `!` or
`&& fail` a failure into a pass. Whether there is a next write depends on how
much the producer writes, which for a compiler's macro list, a report, a log or
`nm` output differs from host to host, so the test fails on some machines and
loads and not others. Read the output whole first and match that:
`out=$(producer)` and then `grep -q pattern <<< "$out"`, or a file in the
test's own run directory where every byte counts, as it does for `cmp`. Where
the producer's own failure decided the outcome, keep it in the condition:
`if out=$(producer) && grep -q pattern <<< "$out"; then` holds exactly when the
pipeline did. A consumer reading a file argument itself, as in
`grep -m 1 pattern file`, is no pipeline. A pipeline whose status is discarded
on purpose, as in `diff a b | head -n 40 >&2 || true`, may be cut short.

---

## Native kernel refinement checks (M7)

Run from the actual checkout with Rocq 9.3.0 and a supported C++23
compiler (see the pinned toolchain below). These are separate from
M5/M6 replay and do not certify the universal native-execution endpoint.

```sh
CXX=g++-14 bash tools/formal/verify_native_kernel_host.sh
CXX=g++-14 bash tools/formal/verify_native_source.sh
make ci-formal JOBS=8
make ci-formal-full JOBS=8 FORMAL_SHARDS=34
```

The host gate verifies the `native-source.blobs` inventory, runs native
source transport and budget mutations, storage and Builder helper tests,
compiles all 14 kernel translation units with ASan/UBSan, and runs the
focused regressions. For isolated debugging use:

```sh
CXX=g++-14 bash tools/formal/verify_native_storage.sh
CXX=g++-14 bash tools/formal/verify_native_builder.sh
CXX=g++-14 bash tools/formal/verify_native_type_admission.sh
CXX=g++-14 bash tools/formal/verify_checked_substitution.sh
```

For the x86-64 ELF comparison of `Builder::subtract`, use Clang and
`llvm-objdump` 22 with libstdc++ 16. The optional object argument checks
the local optimized build in addition to a fresh compile of the pinned
source. Run from the repository root.

```sh
CXX=clang++ LLVM_OBJDUMP=llvm-objdump bash tools/formal/verify_native_wide.sh \
    build/dev/kernel/CMakeFiles/cppl_kernel.dir/src/linear.cpp.o
```

The command compares fifteen instruction ranges (599 bytes), their symbol
offsets and two diagnostic literals with `NativeX86Bytes.v`, `NativeX86Traversal.v`,
`NativeX86Diagnostics.v` and `NativeX86ErrorBytes.v`. It checks five PLT32
relocations for clone, insert, remove and two calls to `operator new`,
six PC32 relocations for the string loads and runs 45
transport mutations. It also checks field types and offsets, size and
alignment for three checker buffer headers and the linear term node
against `NativeX86Containers.v`, with 17 layout mutations. A layout or code generation
change requires inspecting the new instructions and rechecking the proofs.
The native obligations audit checks the Rocq execution proofs separately.
See [the scope of the comparison](KERNEL.md#source-bound-native-kernel-verification).

The source gate runs the host gate and `tools/formal/check.sh`, compiles
and audits generated source, storage, layout, induction, Builder, certificate,
substitution, frame, typing and fact-row modules, and checks deterministic
recapture. Generated files belong under the build directory (default
`build/formal-native-source`, overridable by `CPPL_NATIVE_SOURCE_DIR`).
The source-fragment marker is not a full-M7 marker. Missing tools, inventory
or capture drift, failed proofs, assumptions or tests must fail the gate.
Do not refresh pins merely to bypass a source mismatch.

The native capture uses Bash, Git, awk/sed, the project's hash tools and C++;
Gallina owns the restricted grammar and interpretation. Source transport
checks malformed bytes, exact escaping, missing/extra sources, symlinks,
per-file drift and test-only access changes. The fact-row snapshot contains
1,266 configurations; the typing snapshot contains 23,280 ordered key and
result records, 3,920 of them element observations over keyed and indexed
domains. The generated Coq checks compare the complete snapshots against
independent model enumerations, including refusals. A native success count or
byte-identical snapshot alone is not that proof.

The universal correspondence is stated over the kernel's source as
`NativeCxxSemantics.v` interprets it. Two further gates check that semantics
against ISO C++ and the proofs against independently stated obligations, and each
has a mutation test ([NATIVE_VALIDATION.md](../tools/formal/NATIVE_VALIDATION.md)):

```sh
CXX=g++-14 bash tools/formal/verify_native_semantics.sh
CXX=g++-14 bash tools/formal/verify_native_obligations.sh
CXX=g++-14 bash tools/formal/test_native_semantics.sh
CXX=g++-14 bash tools/formal/test_native_obligations.sh
```

`verify_native_semantics.sh host` compares the compiled code with the reference
alone and needs no Rocq. The obligations gate reports what is still open;
`verify_native_obligations.sh --complete` fails while anything is, and is the
completion gate of the refinement.

The certification of the scalar fragment is separate from this gate.
`tools/formal/cppl-rocq` certifies the recorded observation of one unit
([REFINEMENT.md](../tools/formal/REFINEMENT.md)); it says nothing about the
native kernel, and no result of it closes M7. `make ci-formal` runs its
regression test, `formal_coq_refinement`. This includes the second Clang
parse for `--certify-erasure`, positive certificates and independent changes
to runtime bodies, helper functions, call targets and source bytes.

For checkpoint review retain the tested commit and dirty-state record,
compiler/Coq versions, full host test logs, Coq module and generated
assumption-audit results, source manifest and capture identities, and
ordinary formal/replay/mutation results. A skipped gate is not a pass.
Rebuild the existing replay test target and rerun the normalization,
translation and proof edge corpora: changed term order can change variable
and certificate positions. See the M5/M6 exit evidence below for their
independent closure requirements.

## Rocq toolchain

The formal toolchain is pinned to Rocq 9.3.0, Stdlib 9.2.0 (its own release
series), and OCaml 4.14.2. Docker formal CI detects the daemon's native
architecture. AMD64 uses the prebuilt
`rocq/rocq-prover:9.3.0-ocaml-4.14.2-flambda` binary source, without opam
installation. Its export validates package versions and preserves the
original switch prefix. ARM64 (including Apple Silicon) builds the same
pinned toolchain natively once in a reusable Docker layer, using the
existing source installer. Subsequent builds reuse that layer, including
when only proofs change or the full CI target is selected. Removing the
Docker build cache or changing installation inputs can require rebuilding
it. No automatic AMD64 emulation or mixed-architecture export is allowed.
Both Ubuntu 24.04 destinations require proof compilation, assumption output,
extraction and native Zarith linking before the image is usable.
An explicit conflicting `DOCKER_DEFAULT_PLATFORM` is rejected by the formal
frontend; unset it to select the daemon's architecture. A manual Docker
build also selects the corresponding `rocq-model` stage via `TARGETARCH`.
Proof-only Docker targets use `rocq-model` without installing LLVM; the
full native formal image retains the existing Ubuntu/LLVM toolchain.
Normal native CI does not pull the Rocq image (BuildKit skips unused stages).
Subsequent builds reuse layers and the existing proof-object cache policy.
The version pins live in `tools/formal/rocq-versions.sh`. The upstream image
uses a version tag, not an immutable digest; record the image digest and
actual toolchain for release evidence. `CPPL_ROCQ_IMAGE` is a Docker build
argument for an explicitly reviewed AMD64 image digest when building manually.
The ARM64 source stage defaults to eight installation jobs; a manual build
can override `CPPL_ROCQ_INSTALL_JOBS` for its memory budget.

For local work, use the Docker targets below, or create a dedicated opam
root (install opam, a C compiler, make, m4, pkg-config, and GMP development
headers first):

```sh
sh tools/formal/install-rocq.sh "$HOME/.cppl-rocq"
export PATH="$HOME/.cppl-rocq/cppl-rocq/bin:$PATH"
rocq -v
make rocq JOBS=16
```

The installer uses a dedicated root and keeps opam sandboxing enabled for
local installs (install the OS sandbox helper, e.g. bubblewrap on Linux).
The native ARM64 Docker branch also uses the source installer; the hosted
AMD64 job uses binaries. `make rocq`, `rocq-clean`, `rocq-module`,
`rocq-profile`, and `rocq-selftest` are aliases of the existing `coq*` targets.
Their `COQ_*` settings and replay executable names remain stable. The native
compiler and scanner are `rocq compile` and `rocq dep`; `ROCQ` selects the
launcher. Legacy `COQC` and `COQDEP` overrides are explicit and disable proof
cache reuse; the compiler must report the pinned Rocq version. The upstream
compatibility commands and legacy `From Coq` library imports remain during
the proof repair phase. No proof statement, resource limit, or acceptance
policy changes. The new cache namespace and runtime/library fingerprints
prevent old Coq objects from being used by the Rocq gate. A successful old
audit is not a successful Rocq audit. Run the clean gate after the upgrade.

## Incremental Coq development and profiling

When repairing proof scripts, avoid rebuilding the C++ frontend and running
replay or mutation tests after every edit. These commands use the same
`tools/formal/check.sh` and full `.vo` compilation as the model gate:

```sh
make coq JOBS=16
make coq-module MODULE=NativeBoundedContext JOBS=16
make coq JOBS=16 COQ_KEEP_GOING=1
make coq-profile JOBS=16
make coq-clean JOBS=16
make coq-selftest
make ci-native-kernel JOBS=16
```

`coq` compiles and audits all model modules and the four generated edge
corpora. `coq-module` compiles only the named module and its transitive
imports; its exit status is **not** a full model/assumption audit. The entire
import graph still has to be valid. `COQ_KEEP_GOING=1` continues independent
branches after a failed proof and returns failure; dependents of that proof
cannot pass. Fix the `.err` file for the first failing dependency. `JOBS`
limits the number of simultaneous `coqc` processes; use a smaller value on
machines short of memory. Direct calls to `check.sh` honor `CPPL_COQ_JOBS`
(or `CPPL_FORMAL_JOBS`), with a default of at most eight processes.

On Linux, set `CPPL_COQ_BOUNDED=1` for a run with a 60 second time limit
and 2,000,000 KiB of virtual memory per compiler process. This mode needs
GNU `timeout`. The scheduler keeps its objects separate from unrestricted
builds, including in the shared cache. The formal container also receives
`OCAMLRUNPARAM` when set. With the memory limit enabled, `OCAMLRUNPARAM=o=38`
makes the OCaml collector reclaim unused space more frequently.

For M7, the following settings kept the recursive `check_under` and
publication assumption checks within both limits in the pinned Linux
image. The larger checks include the transitive proofs of arithmetic
and substitution. With `o=45`, two publication checks exhausted the
per-process memory budget. Use the same settings for the source and
obligations checks.

```sh
export CPPL_COQ_BOUNDED=1
export CPPL_COQ_JOBS=1
export CPPL_SEMANTICS_JOBS=1
export OCAMLRUNPARAM=o=36
```

The semantics gate uses `CPPL_SEMANTICS_JOBS` for the reference build,
the native probe builds, trace workers and Rocq jobs. The default is the
online processor count capped at eight. The driver accepts 1 to 256.
Mutations share this budget. `CPPL_SEMANTICS_MUTANTS` limits concurrent
mutations to four by default, with at most two workers per mutation.
Setting the overall budget to one serializes both levels.

The `AuditBufferCheck`, `AuditBufferPop`, `AuditBufferScope`,
`AuditBufferBinder`, `AuditBufferNested`, `AuditBufferPasses` and
`AuditBufferJoined` modules
each walk a proof that depends on the full checker. Each process releases
its proof data when it exits. `check.sh` counts each module's answers
against its own `Print Assumptions` commands.

The native obligations gate streams each printed answer to `sha256sum`.
The original Rocq output stays available for inspection in the model
directory. The digest pass keeps only the names and digests and creates
no per-answer files. Missing, malformed and repeated answer headers fail
the audit. The mutation checks copy only the compiled `.vo` modules from
the audited model into their work directories.

`ci-native-kernel` (`tools/formal/verify_native_kernel.sh`) runs the full
native-source fragment gate, including native ASan/UBSan regressions,
deterministic capture, all eleven generated-input proof modules and their exact
assumption-count checks, and then the semantics and obligations gates and their
mutation tests. It is not a claim of complete M7 refinement and does not replace
M5/M6 replay or mutation CI.
The generated-input proofs are scheduled in the same dependency graph as the
model; their native captures are still regenerated and verified on every run.

The scheduler uses `coqdep` and the existing GNU Make job pool, without a
barrier at the end of each topological round. A module starts when its own
imports have completed. Missing or cyclic local dependencies are errors.
The cache key includes source bytes, imported keys and object hashes, compiler
and standard-library identities, compiler options and scheduler implementation.
The recorded `.vo`, `.glob` and compiler logs are checked before reuse.
`.vos` or `.vok` files alone never satisfy the full proof check. Coq user startup
configuration is disabled (`-q`); additional external loadpaths disable cache
reuse. The cache is trusted local build state, not an authenticated proof
archive. Do not import cache entries from an untrusted machine.

Native `make coq` and `coq-module` use `COQ_BUILD_DIR` (default `build/formal`)
and the shared `COQ_CACHE_DIR` (default `build/formal-cache`). The M7 source
gate retains its own `CPPL_NATIVE_SOURCE_DIR`. A build-directory lock prevents
simultaneous writes by two model builds. If a process was killed and left a
`.coq-lock`, remove it only after confirming no build is active. The focused
build deliberately does not leave a full `audit.txt` marker. `coq-clean`
forces every module to compile, ignoring both local and shared cache entries;
use a fresh directory or this command for independent proof verification.

For a focused cold profile of the floating-point critical path, use the same
scheduler with its profile option and an isolated output directory:

```sh
CPPL_COQ_JOBS=8 CPPL_COQ_CLEAN=1 CPPL_COQ_PROFILE=1 \
  sh tools/formal/check.sh build/formal-float-profile --module FloatKernel
```

Compare `FloatKernel` in `coq-timing.tsv` and the slowest commands in
`coq-command-timing.tsv` between clean runs on the same toolchain and machine.
The division, rounding and comparison proofs isolate arithmetic lemmas from
large contexts; no floating-point definition, edge or theorem is skipped.
A focused profile is not a full assumption audit.

`coq-profile` runs a fresh compilation with `coqc -time` in a separate build
directory (`COQ_PROFILE_DIR`, default `build/formal-profile`). Inspect
`coq-timing.tsv` (module wall time, sorted descending) and
`coq-command-timing.tsv` (command character ranges and timings), plus per-module
`.out` and `.err` files. A failed proof still returns failure and retains the
completed timing rows. Profile before replacing expensive tactics or splitting
modules; do not weaken statements, skip proofs or replace them with assumptions
for a shorter build. `make coq-selftest` exercises the scheduler, invalidation,
corruption, focused builds and graph errors using a test double; when Coq is
installed it also runs a small real proof smoke test. Neither replaces the
model audit.

All the proof commands and `ci-native-kernel` can also run through the existing Docker
formal image, with no host Coq installation:

```sh
make coq JOBS=16 COQ_DOCKER=1
make coq-module MODULE=NativeBoundedContext JOBS=16 COQ_DOCKER=1
make coq-profile JOBS=16 COQ_DOCKER=1
make coq-clean JOBS=16 COQ_DOCKER=1
make ci-native-kernel JOBS=16 COQ_DOCKER=1 FORMAL_CACHE=1
make ci-formal JOBS=16 FORMAL_CACHE=1
```

The Docker developer `coq` and `coq-module` actions default to a persistent,
content-addressed proof-object volume scoped to the checkout and invoking user.
They do not share or retain the mutable CMake build tree. `FORMAL_CACHE=0`
opts out; `coq-clean` and `coq-profile` never reuse cached objects. The host
profile files are copied to a new directory under `build/formal-profile-docker`.
The cache volume name is printed when used; remove that volume with
`docker volume rm <printed-name>` only when no build is running. Local cache
storage can be reclaimed by removing `COQ_CACHE_DIR` between builds. Normal
`ci-formal` and `ci-formal-full` remain clean by default, with the optional
`FORMAL_CACHE=1` reusing only checked Coq objects, never native build outputs.

## Reference checker tests

From the repository root, Docker is the only host dependency for the local
formal gates (Linux toolchain and Coq/OCaml/Zarith are installed in the existing
CI Dockerfile with its optional formal build argument):

```sh
make ci-formal JOBS=8
make ci-formal-full JOBS=8 FORMAL_SHARDS=34
```

For a memory-constrained machine, set `CPPL_CI_MEMORY_MIB` to a positive
integer. For example, `CPPL_CI_MEMORY_MIB=10240 make ci-formal-full JOBS=2`
requests a 10 GiB limit and no additional swap for the Linux test
container. The container daemon may run it outside the shell's memory
cgroup. The option leaves the image build and the host unchanged. Without
it, the container runtime's defaults apply.

`ci-formal` builds the extracted checker and runs the formal model, architecture,
known-answer, boundary, differential, stress and build-replay tests registered
in CTest. `ci-formal-full` additionally builds all test executables, runs the
ordinary test suite under `replay-suite.sh` and runs the existing replay mutation
suite. Every step must succeed; missing tools or an empty CTest selection fail.
`FORMAL_SHARDS` defaults to 8 and accepts 1 through 64. `JOBS` controls build and
test parallelism. It does not change what is verified.

Both use the Linux `ci-formal` preset and a fresh build Docker volume mounted at
`build/` in the container (including `build/mutations`), never the native build
cache. Successful runs remove the volume. Failed runs print its name and an
inspection command so the build logs, captures and mutation artifacts remain
available. Remove that volume when finished investigating.

Required CI checks the results of **Independent proof replay** and
**Native proof-system mutations**. Reproduce these with `make ci-formal JOBS=4`
and `make ci-proof-mutations JOBS=4`. The latter runs the unmodified control
followed by every entry selected by `--proof-system` in a disposable tree.
The additional observation accounting and replay mutations in
`make ci-formal-full` remain available locally.

The current model, including M7 changes once applied, is audited as it exists
in the checkout; no command can certify an unapplied patch.

For a local history of finite-model enumeration work, run
`cmake --build <build-dir> --target proof-performance`. The target runs
`kernel_model_oracle_test` through CTest and appends three records per passing
run to `<build-dir>/proof-performance.tsv`. Each record identifies the checkout
HEAD, test binary, platform, compiler and configuration. Compare domains built,
assignments visited and evaluation budget charged for the same case across
revisions. The counts avoid timing noise and cover only this evaluator.

The [optional replay build](DEVELOPER_GUIDE.md#1910-rechecking-a-compilation)
has a dedicated target. Reuse its build directory so the Coq model test can
check the same source, import and toolchain keys as extraction. After editing
the checker, run the focused tests first.

```sh
cmake --build build/replay --target coq-replay-tests --parallel
ctest --test-dir build/replay --parallel 8 --output-on-failure --no-tests=error \
  -R 'architecture_coq_replay_boundary|formal_coq_(adapter_protocol|known_|fact_rows|wire_boundary|evidence_boundary|samples)'
```

For review, include the model audit, all stress shards and the compiler
fixtures. The last test compiles each verified unit twice, compares its
evidence byte for byte and checks tampered documents and fuzz seeds.

```sh
ctest --test-dir build/replay --parallel 8 --output-on-failure --no-tests=error \
  -R 'architecture_(formal_model|coq_replay_boundary)|formal_kernel_model|formal_coq_'
```

The default eight stress shards use distinct deterministic seeds.
`CPPL_COQ_STRESS_SHARDS` accepts 1 through 64 at configure time. Each shard
adds 21,000 proof, 6,000 term and 2,500 certificate inputs plus solver
proposals. A failing batch leaves its wire data, expected and actual output
and per-case origins under `build/replay/tests/work/`. Compare statuses and
exit codes. Any disagreement fails the test. The tests of the exact
certificate model also exercise products outside the native range.

### M5 and M6 exit evidence

The focused selection above also covers the registered resource-limit,
capture, build-replay and closure-protocol tests. Before running it, build the
whole replay configuration when preparing milestone closure; the smaller
`coq-replay-tests` target alone is not the ordinary regression suite.
After the focused tests pass, run the ordinary suite with observation and
then the replay mutation suite (use a new capture directory on every run):

```sh
cmake --build build/replay --parallel 8 &&
ctest --test-dir build/replay --parallel 8 --no-tests=error --output-on-failure \
  -R 'architecture_(formal_model|coq_replay_boundary)|formal_kernel_model|formal_coq_' &&
bash tools/formal/replay-suite.sh build/replay build/replay-capture 8 &&
bash scripts/test-mutations.sh --coq-replay --jobs 8
```

For replay mutations partitioned across isolated build directories, compare
the union of the `--only` groups with `--coq-replay --list` on the tested
revision. Check for duplicate or missing names and retain the control,
per-mutation test and restoration logs for each group. A failure to compile
a mutation leaves its behavior untested.

The jobs argument to `replay-suite.sh` also controls replay of independent
verification calls, up to the number of online processors. Each worker
checks the batches of a call in order. The capture summary requires every
worker to succeed, an unchanged list of calls and one receipt per call.
For a serial comparison, run `check-capture.sh` on the same records with
the same emitter and checker and omit the fourth argument.

The closure record must identify the tested commit, any local changes,
platform, native compiler, Coq, OCaml and Zarith versions, and configured shard
count. Retain the CTest log, closed model and replay assumption audits, the
extraction result, capture summary and mutation report. `M5 COMPLETE` from
the capture checker establishes the recorded accounting and differential
agreement, not complete coverage of every native checking path. Review
remaining paths and resource-limit discrepancies against the M5 criteria in
`STATUS.md`. The M6 build replay test must demonstrate successful independent
verification of the anchored multi-unit bundle and reject missing, exchanged,
changed and stale inputs and artifacts. Do not count a failed build, a skipped
check, an empty selection, a surviving mutation or an execution error as a
pass. Run again after integrating changes to the mathematical core.

`formal_coq_resource_policy` exercises type admission, structural depth and
canonical evidence representability at their actual native boundaries.
`formal_coq_resource_correspondence` compares native normal forms or refusals,
term ordering and the ordered arithmetic constraint systems with the existing
extracted model, including intermediate overflow and cancellation cases.
The latter is an integration gate: the shared M7 execution model must supply
native normalization and builder correspondence. Neither test is expected-fail.
Do not introduce a separate normalization or translation calculus in replay.

Build replay manifest version 5 binds the source syntax and erasure
observations and the extracted erasure checker. `formal_coq_erasure`
tests contextual uses of keywords, omitted and extra annotations,
predicates, calls, arguments, indexed types, directives and executable
bytes. It runs a program with volatile writes and cleanup on normal and
exceptional exits. The build test checks units with no claims and detects
substitution of either observation. Capture and verify both require one
exact `ERASURE-CERTIFIED` line and a successful exit for every unit.

The manifest also binds a separately recorded
claim inventory generated from the verifier's obligations and results, before
proof serialization. It includes the ordered claims, their goals, premises,
locations, context and trust classes. The reference transport compares the
inventory to the canonical evidence before accepting a bundle for replay.
This is completeness relative to the generated program and the supplied build
plan, not a proof of source-to-core completeness. The canonical format's
existing resource limits are retained: an unrepresentable proof must cause
requested evidence emission to fail, not disappear from the document. The
independent inventory is compared after canonical round-trip on every evidence
publication, not just build-plan capture. A deep M5 observation may use the
private typed wire; it is not a substitute for public canonical M6 evidence.

Public proof replay now invokes the shared M7 bounded execution through
`ReplayExecution.v`. The direct certificate and constraint-system differential
probes use the same runner and builder as arithmetic proof steps. The separate
resource-policy tests retain their known-answer cases; none can publish a proof.
Boundary tests also exercise normalization budgets inside actual proof judgments.
Use the Rocq toolchain and the existing extraction/audit entry points.

---

# 2. What each CI preset corresponds to

Preset names are a stable, project-owned API. A workflow job and a developer
name the same one.

| Preset | GitHub job | Runs locally on |
| --- | --- | --- |
| `ci-quality` | Quality | Linux, or Docker; macOS for a native preview |
| `ci-linux-gcc` | Build & test / Linux GCC | Linux, or Docker |
| `ci-linux-clang` | Build & test / Linux Clang | Linux, or Docker |
| `ci-linux-interop` | Build & test / Linux C++ integration | Linux x86-64 with runtimes, or Docker on x86-64 |
| `ci-macos-llvm` | Build & test / macOS LLVM | macOS |
| `ci-windows-clang-cl` | Build & test / Windows Clang-CL | Windows |
| `ci-asan-ubsan` | AddressSanitizer and UndefinedBehaviorSanitizer | Linux, macOS |
| `ci-asan`, `ci-ubsan` | none; each sanitizer alone | Linux, macOS |
| `ci-tsan` | ThreadSanitizer (nightly, four shards) | Linux |
| `ci-fuzz` | Fuzzing | Linux, macOS (LLVM, not AppleClang) |

A sanitizer finding fails the run. ASan stops at its first report by default;
UBSan would print its report and let the program carry on, so a test that hit
undefined behavior would still pass, and it is built with
`-fno-sanitize-recover=undefined` to stop the same way.

The two instrument different things and run together, so one build and one run of
the suite checks for both. `asan-ubsan` is the local preset, `make asan-ubsan`.
`asan` and `ubsan` each enable one, to tell a finding or a cost apart.

The sanitizer presets build at `-O1` with assertions, debug information and frame
pointers kept and tail calls left as calls, the configuration the sanitizers'
documentation recommends. The whole suite runs as it would at `-O0`, only faster,
but an access the optimizer removes is not checked. Under AddressSanitizer a
test records four frames of each allocation's stack (`malloc_context_size`); run
a command by hand for all of them. `asan-o0`, `ubsan-o0` and
`tsan-o0` build the same without optimization, for that case and for a report
whose frames or variables the optimizer merged: `make test PRESET=asan-o0
TESTS=<regex>`. `ci-fuzz` is an optimized build already.

Every build-and-test preset is three commands:

```sh
cmake --preset ci-macos-llvm
cmake --build --preset ci-macos-llvm
ctest --preset ci-macos-llvm
```

The Quality job builds nothing. It runs the repository checks, configures, and
runs the formatting check and static analysis:

```sh
cmake -P cmake/ci/CheckHostPaths.cmake
cmake -P cmake/ci/CheckPresetLayout.cmake
cmake --preset ci-quality
cmake --build --preset ci-quality --target format-check
cmake --build --preset ci-quality --target lint
```

`tools/ci/run-preset.sh` holds these commands, once, as the workflow runs them.
`tools/ci/native.sh` and `tools/ci/linux.sh` both run it, so neither a native
run nor a container run can do something different from GitHub. The
`ci_workflowsteps` test (`cmake/ci/CheckWorkflowSteps.cmake`) fails when the
script and `.github/workflows/ci.yml` disagree about any job's commands.

Each preset builds in its own directory, `build/ci/<name>`, so no compiler ever
reads another compiler's cache. `cmake/ci/CheckPresetLayout.cmake` enforces
this.

---

# 3. Native profiles

## macOS

Needs Homebrew LLVM. AppleClang is not a substitute and the configuration will
not silently fall back to it.

```sh
brew install llvm@22 ninja
make ci
```

`tools/ci/native.sh` discovers the installation with `brew --prefix llvm@22`
and exports it as `LLVM_ROOT`. No Homebrew path is committed anywhere.

`ci-macos-llvm` enables `CPPL_REQUIRE_APPLE_INTEROP`. Install Xcode with
the macOS and iOS Simulator SDKs, Swift and an available iPhone simulator,
and run `xcodebuild -runFirstLaunch` once: until its system components are
installed, `simctl` asks an administrator for them and lists no device.
The Objective-C++ programs, Foundation with ARC on and off, and the Swift
bridge on macOS and the simulator must run. A missing runtime or a device
that fails to boot fails this preset. Portable builds can report a skip.

## Linux

```sh
make ci                      # native clang
./tools/ci/native.sh ci-linux-gcc
```

### C++ integration release check

For the Linux x86-64 profile, install GCC with C2x or C23 support, the GNU
Objective-C runtime, libc++, the JNI headers and tools from a JDK, Node
with Node-API v8 headers, and Clang 22 with its WebAssembly backend and
`wasm-ld`. See [runtime setup](DEVELOPER_GUIDE.md#jvm-node-and-webassembly-callers).

```sh
sh tools/ci/native.sh ci-linux-interop
```

The preset builds the compiler, `cppl-vir` and the unit tests selected by
`cppl_cpp_integration`. CTest runs the `cpp_integration` label, covering
the [integration and standard mode tables](STATUS.md#c-integration-status)
and [FFI checks](STATUS.md#ffi-status), including Linux assembly,
POSIX reads and the native scalar contract checker. The C matrix runs
Clang and GCC clients against static and shared libraries, including
Clang C23 and GCC's C2x dialect where GCC lacks the C23 spelling.
The Objective-C++
programs and native Objective-C clients of static and shared ELF libraries
must run with GNU libobjc. The profile also checks language selection in
the editor, erased headers, interface integrity and library substitution.
`architecture_cpp_coverage` checks each implemented row in these three
tables against the enabled tests selected by the profile.
It requires each C++ mode to cite `conformance_standard_modes`. That
suite runs independent compiler and linker checks in separate working
directories under `CPPL_TEST_JOBS`. The verification suites also exercise
C++26 alongside earlier modes, including the library configuration read
from each unit's own headers. The shell matrix and native module tests
stay out of `make agent-iterate`, which builds only the selected compiled
suite and its dependencies.
Missing JNI, Node-API, Objective-C or WebAssembly dependencies fail this
check. Portable presets report those tests as skipped when unavailable.
The Apple runtime checks
still require macOS.

## Windows

Windows is tested on Windows. WSL, Wine and a Linux container are a different
compiler and a different ABI, so none of them count as Windows coverage.

The executables ask for a stack of 8 MiB there (`cmake/StackSize.cmake`).
Windows gives a thread 1 MiB unless the executable says otherwise, and the
compiler's limits on a verified body are set for the 8 MiB a first thread has
on Linux and macOS.

Install once:

```powershell
choco install llvm --version=22.1.7
choco install ninja cmake
```

Then, from an "x64 Native Tools Command Prompt for VS 2022" (clang-cl needs the
MSVC headers, libraries and ABI):

```powershell
pwsh tools/ci/windows.ps1
```

or the presets directly:

```powershell
cmake --preset ci-windows-clang-cl
cmake --build --preset ci-windows-clang-cl
ctest --preset ci-windows-clang-cl
```

---

# 4. Linux through Docker

Docker reproduces the Linux compilers on a non-Linux host. It reproduces Linux
only -- it says nothing about macOS or Windows.

```sh
make ci-linux-gcc
make ci-linux-clang
make ci-linux-interop
make ci-quality
```

`make ci-quality` runs the Quality job where GitHub runs it, on Linux: natively
on a Linux host, and through Docker anywhere else. Lint reads the system
headers, and Linux declares POSIX names in different internal headers than
macOS, so a macOS lint passing does not show the Linux one would.

The container runs the same presets as everything else:

```sh
cmake --preset ci-linux-gcc
cmake --build --preset ci-linux-gcc
ctest --preset ci-linux-gcc
```

`docker/ci/Dockerfile` pins the same LLVM major version as the runner.
The `interop` stage adds the test runtimes and SDKs for the
[C++ integration release check](#c-integration-release-check).

The Linux build tree lives in a named Docker volume, not in the checkout, so it
cannot collide with the host's own `build/ci`. Each run has a volume of its own,
removed when the run ends, so two runs at once -- from two checkouts or two
sessions on one host -- never build into or delete each other's tree.

---

# 5. Clean builds

CI presets always configure from nothing. A reused cache hides the defects this
system exists to find: a stale compiler path, a dependency that is only found
because a previous configure recorded it, a generated file no longer produced,
a source file missing from source control.

```sh
make ci-clean          # remove every CI build tree
./tools/ci/native.sh ci-macos-llvm --dirty   # keep the tree, for debugging
```

`--dirty` is for iterating on a failure. It is not CI parity.

---

# 6. Host-environment leakage

CMake folds `CFLAGS`, `CXXFLAGS`, `CPPFLAGS` and `LDFLAGS` into the build on the
first configure. A developer shell that exports one silently changes what gets
built. Both of these were found on a real machine, left behind by an unrelated
Homebrew package:

```
LDFLAGS=-L/opt/homebrew/opt/wxwidgets/lib
  -> ld: warning: search path '/opt/homebrew/opt/wxwidgets/lib' not found

CPPFLAGS=-I/opt/homebrew/opt/wxwidgets/include
  -> an include path the runner does not have, searched before the real ones
```

That is a build the runner never performs, and nothing in the repository
records it. CI presets therefore refuse to inherit these variables
(`cmake/ci/HostEnvironment.cmake`), and the launchers clear them.

Developer presets are unaffected; exporting `CXXFLAGS` to try something is
legitimate.

Four checks run without configuring anything, and each is also a CTest test (`ci_hostpaths`, `ci_presetlayout`, `ci_frozendocuments`, `ci_filelength`); `make ci-checks` runs all four:

```sh
cmake -P cmake/ci/CheckHostPaths.cmake        # committed machine-specific paths
cmake -P cmake/ci/CheckPresetLayout.cmake     # preset conventions
cmake -P cmake/ci/CheckFrozenDocuments.cmake  # draft versions or release digests
cmake -P cmake/ci/CheckFileLength.cmake       # no C++ file over 1000 lines
```

`CheckHostPaths` does not ban absolute paths. It requires that a toolchain
location be discovered (`brew --prefix`, `llvm-config`, `find_program`) or
supplied by the environment, rather than committed as an assumption.

For versions from 1.0.0 onward, `CheckFrozenDocuments` recognizes a draft
when the first version heading in `CHANGELOG.md` reads
`## <project version> (unreleased)`. It checks the draft version in
`SPEC.md`, `GRAMMAR.md` and `STATUS.md`. Draft edits can keep the same
version without updating digests. Both draft and release checks compare
the kernel and formal-core versions in `KERNEL.md` with the version header.

Tagged builds reject an unreleased draft. Run the same release check locally
with `cmake -DCPPL_REQUIRE_FROZEN=ON -P cmake/ci/CheckFrozenDocuments.cmake`.
At release, replace the draft headers with `**Frozen:** C++L <version>.`
and record the freeze and both document digests in `STATUS.md` under G17.
Each digest row has the form `` | `docs/SPEC.md` | `<sha256>` | ``, using
LF line endings. A change to released text requires an RFC and a new version.

`CheckFileLength` holds every C++ source and header in the tree (`.cpp`, `.hpp`,
`.h`, `.cc`, `.cxx`, `.hxx`, `.ipp`, `.inl`, `.tpp`, tests and fixtures
included) to at most 1000 lines, and names each file over the limit with its
count (AGENTS.md 36). Build trees, `tmp/`, version control and tool state, and
installed dependencies are not counted, and no file is exempt.
`ci_filelength_fixtures` (`tests/ci/file_length.cmake`)
runs the check over trees built to show what it refuses and what it must not
count.

---

# 7. Unavailable environments

`make ci-full` reports an environment it cannot run as `SKIPPED`, with the
reason, and never as a pass:

```
  PASS     ci-macos-llvm (native)
  PASS     ci-linux-gcc (docker)
  SKIPPED  ci-windows-clang-cl (needs a real Windows host)

Skipped environments were NOT verified on this host.
```

A green summary means the environments named in it actually ran.

---

# 8. Adding a compiler

1. Add a `ci-<name>` configure preset inheriting `ci-base`, with
   `binaryDir` set to `${sourceDir}/build/ci/<name>`.
2. Add build and test presets of the same name.
3. Add a matrix entry to `.github/workflows/ci.yml` that installs the compiler
   and calls that preset. The job gets no `-D` flags of its own.
4. If it is a Linux compiler, make sure `docker/ci/Dockerfile` provides it.
5. Run `cmake -P cmake/ci/CheckPresetLayout.cmake`.

Configuration that belongs in the preset, never in the workflow: build type,
warning policy, sanitizer selection, binary directory, project feature
switches, CTest configuration.

The workflow keeps only genuinely runner-specific setup: installing packages,
selecting a compiler, and exporting `LLVM_ROOT`.

---

# 9. Optional pre-push hook

Not installed automatically. If you want it:

```sh
printf '#!/bin/sh\nexec make ci\n' > .git/hooks/pre-push
chmod +x .git/hooks/pre-push
```

`make ci` is the native profile and takes a few minutes. `make ci-full` adds
the Docker Linux environments and takes considerably longer; it is a better fit
for a release branch than for every push.

---

# 10. Hardening

The `release` and `dev` presets and every `ci-*` build-and-test preset set
`CPPL_ENABLE_HARDENING`, so the configuration GitHub tests on each push is the
one that ships. `cmake/Hardening.cmake` holds the flags, per platform:

| Mitigation | Linux (GCC, Clang) | macOS | Windows (clang-cl) |
| --- | --- | --- | --- |
| Stack canaries | `-fstack-protector-strong` | same | `/GS` (default) |
| Stack clash probing | `-fstack-clash-protection` | not available | default |
| Control-flow integrity | `-fcf-protection=full` (x86-64), `-mbranch-protection=standard` (AArch64) | arm64e only | `/guard:cf`, `/CETCOMPAT` |
| Checked libc calls | `_FORTIFY_SOURCE=3` outside Debug | libc default | n/a |
| Standard library assertions | `_GLIBCXX_ASSERTIONS` | `_LIBCPP_HARDENING_MODE_FAST` | n/a |
| Position-independent executable | `-fPIE -pie` | always | default |
| Read-only relocations, non-executable stack | `-z relro -z now -z noexecstack` | dyld default | default |

None of them changes what a correct program computes; they make a defect
harder to exploit and fix none. A sanitizer preset turns hardening off, and
configuring both is an error: fortified libc calls bypass what ASan
intercepts.

A flag that is set is not a mitigation that is present, so
`architecture_hardening` reads the linked `cppl`, `cppl-lsp`, `cppl-format`,
`cppl-spec-rules`, `cppl-dev`, `cppl-mcp` and `cppl-bench` with `llvm-readobj` and `llvm-nm`. It fails when an ELF file
is not PIE, lacks RELRO or BIND_NOW, has an executable stack, or never calls
`__stack_chk_fail`, and when a Mach-O file lacks `MH_PIE` or the stack
protector. A target that stops linking `cppl_project_options` loses its flags
without a build error; this is what notices. Windows reports its mitigations
in a form the test does not read yet, so there the flags are set but not
checked.

---

# 11. Fuzzing

The targets in `tests/fuzz` exercise readers and construct programs and
proofs from bounded choices. Each checks a functional property in addition
to the sanitizer checks.

| Target | Reads | Properties |
| --- | --- | --- |
| `lsp_message` | the language server's standard input | only `json::Error` refuses a stream; no allocation above 16 MiB, whatever a header states |
| `json` | every JSON-RPC body | only `json::Error` refuses a body; what `dump` writes parses back to itself |
| `mcp` | `cppl-mcp`'s standard input | every message is answered by one well-formed response or by none, and no input ends the server |
| `lsp_uri` | the `file://` URI of each document | a path holds no NUL; a path's URI converts back to the path |
| `frontend` | C++L source text | Checks token spellings, spans and EOF, repeated recognition and projection diagnostics, source mappings, and erasure with canonical lowerings. |
| `erasure` | choices of declarations, contracts, ghost state, paths, loop clauses, line markers and validators | Compares every runtime byte with an independently constructed C++ program and checks all six erasure guarantees. |
| `evidence` | proof evidence and document bodies | Checks canonical encoding, one verdict per obligation and kernel acceptance for every proven obligation. |
| `kernel_evidence` | signed arithmetic proofs over 8, 16, 32 and 64 bits | The kernel checks scaled sums, integer splits and disjunction cases. Serialization and replay preserve the proof and distinguish unconditional, assumed and relative results for the same statement. |
| `certificate` | resource certificates and their bodies | Checks canonical encoding and the reasons and assumptions reported by the independent resource checker. |
| `interface` | every verification interface a unit imports, as written and with its checksum recomputed | a refusal says why; only canonical text is accepted, so what was read is what the writer produces for it, and it reads back the same |
| `proof_cache` | every proof-search cache entry, alone and as the proof of an entry otherwise this compiler's, for a goal that holds and one that does not | a refusal says why; an entry is read only when it is the entry this compiler writes for the goal asked; no entry read for a false goal holds a proof the kernel accepts |
| `kernel_proof` | a derivation the bytes choose rule by rule, sometimes with a deliberate defect | the verdict is deterministic; an acceptance carries the goal; no accepted goal is false in any interpretation of the independent model |
| `kernel_terms` | a term the bytes choose | normalization keeps a term's type and value and is idempotent; substitution and shifting mean what the independent model evaluates them to; a budget refusal is not a finding |
| `kernel_arithmetic` | machine-integer facts and a goal, with evidence from the untrusted refutation search or automation, sometimes corrupted | those of `kernel_proof`: the kernel accepts no certificate for a false goal |
| `kernel_certificate` | an integer system and a certificate decoded directly | the verdict is deterministic; a refusal says why; an accepted certificate leaves no point of a searched box satisfying the system |
| `kernel_definitions` | a recursive equation, rank and inputs used as a family index | the emitted definitions agree with independent integer iteration, the adjacent nonmember is refused and malformed equations leave the context unchanged |

The samples of `kernel_proof` and `kernel_arithmetic` that take their evidence
from the automation allow each goal's search 32 systems of the refutation
search (`kAutomationEffort` in `tests/support/kernel`). The compiler's own
searches are not bounded this way. The property tested is the kernel's answer
to what is proposed, and an unbounded search for one goal of two comparisons
took 10 s under the sanitizers
(`tests/fuzz/corpus/kernel_arithmetic/many-refutations`).

Every build supports corpus replay. The fuzz preset also runs a search.

- Every build links it with `tests/fuzz/replay.cpp` and registers
  `fuzz_<name>_replay`, which runs it over `tests/fuzz/corpus/<name>/`. That
  happens on every compiler and under each sanitizer preset. Select these
  checks alone with `ctest --test-dir build/dev -L '^fuzz-replay$' --output-on-failure`
  after building the `fuzzers` target. Replay runs every file in name order,
  including zero-byte inputs, and prints its path before calling the target.
  Each directory must be nonempty and contain only regular files. Symlinks,
  incomplete reads and files over 64 KiB fail the test. This bound allows
  replay of a saved input longer than the current search's `MAX_LEN`.
- `ci-fuzz` (the GitHub "Fuzzing" job, `make ci-fuzz`,
  `tools/ci/linux.sh fuzz`) links libFuzzer, builds only the targets, and runs
  `fuzz_<name>_search` under ASan and UBSan: `CPPL_FUZZ_RUNS` inputs (200000)
  from seed `CPPL_FUZZ_SEED` (1), 10 s per input, 2 GiB of memory. A fixed
  seed and count make a failure repeat when the run does; a change to the code
  changes the path the search takes. The work is fixed, not the time: a kernel
  search's inputs grow costlier as its corpus grows: on a 32-thread x86_64
  workstation `kernel_terms` took 513 s to 593 s and `kernel_proof` 265 s to
  797 s, depending on what else it ran. A search may take
  `CPPL_FUZZ_TIMEOUT` seconds (3600), and the preset runs four at a time.

CTest requires each target's replay to pass before its search starts.
The same compiled target object runs in both. The `erasure` and
`kernel_evidence` targets also run `fuzz_<name>_combinations` as a prerequisite.
Those 1,024 cases per target cover all 256 combinations of erasure options
and every certificate shape at every width, including the endpoint values
of both the addend and multiplier. `fuzz_replay_contract` checks the runner's
exit codes and diagnostics with valid and invalid corpus directories.

For a quick check of the proof generator, model and derived definitions,
build just their targets in a configured development tree. The replay
includes the saved slow quantifier cases.

```sh
cmake --build build/dev --target kernel_model_oracle_test kernel_definitions_test kernel_definition_allocation_test unit_evidence_test fuzz_kernel_proof fuzz_kernel_definitions
ctest --test-dir build/dev -R '^(kernel_model_oracle_test|kernel_definitions_test|kernel_definition_allocation_test|unit_evidence_test|fuzz_kernel_(proof|definitions)_replay)$' --output-on-failure
```

With reference replay enabled, `formal_coq_definitions` compares the
definition corpus and every supported rank against the extracted checker.
For the scoped native mutation run use
`bash scripts/test-mutations.sh --proof-system` ([selection and failure
conditions](MUTATION_TESTING.md#1-what-a-run-does)).

For a short local search in a configured fuzz tree, use a separate
working corpus. This leaves the CI run count and corpus unchanged.

```sh
cmake --build build/ci/fuzz --target fuzz_kernel_proof fuzz_kernel_proof_replay
ctest --test-dir build/ci/fuzz -R '^fuzz_kernel_proof_replay$' --output-on-failure
cmake -E make_directory build/ci/fuzz/proof-smoke
bash tests/support/bounded.sh build/ci/fuzz/bin/fuzz_kernel_proof -seed=1 -runs=4096 -max_len=1024 -timeout=10 -rss_limit_mb=2048 -artifact_prefix=build/ci/fuzz/proof-smoke/ build/ci/fuzz/proof-smoke tests/fuzz/corpus/kernel_proof
```

When a search fails, libFuzzer writes the input under
`build/ci/fuzz/tests/fuzz/<name>/artifacts/`. Run it with
`build/ci/fuzz/bin/fuzz_<name> <file>`, shrink it with `-minimize_crash=1`,
fix the cause, and add the input to `tests/fuzz/corpus/<name>/` as
`regression-<what it broke>`: the replay test then holds the fix on every
compiler. What a search finds otherwise stays under `build/`.

For a longer run than CI's, call a target directly, for example
`build/ci/fuzz/bin/fuzz_json -max_total_time=600 -max_len=65536 <empty dir> tests/fuzz/corpus/json`.
A new target is a `<name>.cpp` defining `LLVMFuzzerTestOneInput` that states
its properties with `cppl::testing::fuzz::require`, seeds in
`corpus/<name>/`, and one `cppl_add_fuzz_target` line.

libFuzzer needs LLVM Clang: AppleClang ships without it, and `ci-fuzz` uses the
LLVM named by `LLVM_ROOT` (`tools/ci/native.sh` finds it). Windows has no
`ci-fuzz`; the replay tests still run there.

---

# 12. Static analysis

`lint` runs `.clang-tidy` over every translation unit and header, and every
finding is an error. Beyond the analyzer, `bugprone`, `cert`, `concurrency`,
`performance` and `portability`, it enforces the checks that guard ownership
(`owning-memory`, `no-malloc`), lifetime (`missing-std-forward`, the coroutine
capture checks, `misc-coroutine-hostile-raii`), bounds
(`pro-bounds-array-to-pointer-decay`), initialization (`init-variables`,
`pro-type-member-init`), exception safety (`bugprone-exception-escape`), C
varargs (`pro-type-vararg`), mutable globals and misleading or confusable
source text (`misc-misleading-bidirectional`, `misc-confusable-identifiers`).

A check is adopted by measuring it first, never by enabling it and suppressing
what it finds:

```sh
run-clang-tidy -p build/dev -checks='-*,<check>' -quiet
```

Its findings are fixed in the same change. Where a construct is genuinely
required, as in the crash handler's signal-safe globals, a
`NOLINTNEXTLINE(<check>)` names the check beside the comment stating why. The
checks measured and left off are listed, with the reason, at the top of
`.clang-tidy`.
