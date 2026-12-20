# Local agent tools

Run from the checkout with Bash. Always
apply the mandatory rules and run the project's required CI checks.

```sh
bash scripts/agent-tools.sh
bash scripts/cppl-context feature termination
bash scripts/cppl-context feature termination --rules
bash scripts/cppl-context implementation termination
bash scripts/cppl-context tests termination
bash scripts/cppl-context status termination
bash scripts/cppl-context trust termination
bash scripts/cppl-context changed --tests
bash scripts/cppl-context changed --review
bash scripts/cppl-context symbol checkTermination --budget 3000
bash scripts/cppl-context locks BoundedKernel
bash scripts/cppl-context locks BoundedKernel.bounded_kernel_sound --detail
bash scripts/cppl-context mutations kernel/src/check.cpp
bash scripts/cppl-context mutations reflexivity-equality --detail
bash scripts/cppl-context math
bash scripts/cppl-context math div --offset 12
bash scripts/cppl-context math math_Z_square_nonneg --detail
bash scripts/cppl-context math parity --replay REPLAY_DIR
bash scripts/cppl-context math --backlog
bash scripts/cppl-context math kernel-rejection --backlog --offset 12
```

Omit the topic for counts per file. Both commands search literal, case-sensitive
text across entire rows and show up to 15 locations, IDs and target paths.
Narrow broad matches by module, path, test or ID. Use an exact ID with
`--detail` for hashes or full mutation rows. Both commands default to
`--budget 2048` bytes. A budget failure emits no partial results.
The mutation lookup covers native and replay entries in the shell script
and the formal semantics TSV. Run the normal checks on the complete files.

Math queries summarize headers or search literal text in names, headers
and statements. Pages show up to 12 IDs within a 2048-byte default budget.
Use the directory printed by reconstruct.sh for `--replay`. This filters
published names only. Check aliases and semantics before selecting laws.

RTK and code-review-graph are independent, optional local tools. Builds,
verification and CI require neither. The diagnostic skips missing tools.
The graph probe uses cached embeddings, jq and timeout and tests the CLI
server independently of client registration. Without the graph CLI the
symbol view lists literal Git matches and cannot infer call relationships.
With the graph, check ambiguous names and retry
with a qualified name. Status and trust search heading substrings literally.
Implementation and matrix queries use exact feature headings. When a matrix
heading differs, consult TEST_MATRIX.md as well as the listed manifest paths.

Start with `bash scripts/cppl-context changed` to list matching features and
unmapped paths. Request details per feature to keep the output small.
Feature and changed views accept --rules, --review (completion criteria)
or --tests (candidate paths). Changed uses the working tree against HEAD
including staged and nonignored untracked paths. Review unmapped paths,
dependencies and interactions separately. Keep manifest paths and IDs as
single unquoted block-list items. For --rules build cppl-spec-rules first or
set CPPL_SPEC_RULES to its executable path. The default is build/dev/bin.
Extraction includes cross-family IDs and referenced TCB paragraphs from TRUST.md.
The optional --budget counts bytes and refuses oversized results with exit 3
without returning partial rules. It does not estimate model billing.

Run `make agent-check` with a current cppl-spec-rules in BUILD_DIR
(`make spec-rules-check` builds it). This local preflight checks startup size,
rule routing, manifest paths, file lengths, citations, mutation anchors and
context regressions. REVIEW lines flag changes for human judgment.
Use `make agent-build`, `make agent-test` and `make agent-lint` for abbreviated
reports from the existing targets. Each invocation prints a unique full log
under tmp/agent. The wrapper preserves the child status. Make itself returns
its usual failure status. These targets do not replace check or full CI.

## Fast iterations

For each edit, run the smallest relevant compiled suite in the current
development build. For an arithmetic change that crosses suites, run the
group. Both commands rebuild only the selected targets and dependencies
and run the complete registered tests under CTest. They require no GPU.

```sh
make agent-iterate TEST=kernel_float_differential_test
make agent-iterate
```

`TEST` takes one exact compiled target ending in `_test` whose CTest name
matches. The default group covers integer and floating arithmetic, definedness,
substitution, normalization and translation. Select another configured preset
with `PRESET=name`. Use the printed log to inspect failures.

For changes spanning components or script tests, use `make ci-fast SCOPE=cxx`
in a configured tree. Run the required broader checks before completion.
`make agent-test` retains its full build even when `TESTS` filters CTest.
Reserve GPU stress for additional coverage when it benefits the task.

## GPU test selection

When adding differential stress coverage, choose the workload that matches
the change. Use `wide` for signed 128-bit division and remainder, `binary32`
or `binary64` for floating arithmetic and conversions. Run the combined
profile in one process when all six workloads are relevant.

Keep the normal CPU workflow for short runs. For GPU stress, follow the
[build instructions](../../tests/gpu/README.md#build-and-run) once, then
refresh the target and confirm the physical device index. For example,
when the selected GPU is device 0, run the following for wide division.

```sh
cmake --build --preset gpu
bash tests/support/bounded.sh build/gpu/bin/cppl_gpu_tests devices
CPPL_TEST_JOBS=8 bash tests/support/bounded.sh build/gpu/bin/cppl_gpu_tests stress --workload wide --device 0 --batch 65536
```

Change `wide` to the selected workload or omit `--workload wide` for the
combined profile. Before first use or after changes to the device or
workload, replace `stress` with `bench --profile stress` for the
same selection. Use the GPU for subsequent runs when repeated successful
comparisons show `coverage=matched` and `cold_speedup` consistently above
1. A benchmark already checks those cases. Avoid repeating it on every edit.

If GPU support is unavailable, continue with CPU tests and report any
requested GPU coverage that could not run. Report failed or incomplete
runs and use the printed CPU replay command for discrepancies. GPU models
are supplementary. Only `validate` also runs the matching production CPU
operations over the corpus. Preserve every required test and release gate.

## Rocq navigation

Run `bash scripts/cppl-context rocq` followed by a query below. Append
`--budget BYTES` to refuse large output. No Rocq installation is needed for
navigation. Use the pinned toolchain for verification (tools/formal/README.md).

| Query | Result |
|---|---|
| `changed` | Tracked edits against HEAD and untracked source paths |
| `module ErasureCore` | Declaration lines, kinds and names |
| `theorem ErasureCore.execute_erasure` | Source statement, also works for definitions |
| `proof execute_erasure` | Statement through Qed or Defined |
| `deps ErasureCore` | Direct imports |
| `users ErasureCore` | Direct importers |
| `impact ErasureCore` | Transitive importers |

Qualify ambiguous names with the file stem. The text scanner targets ordinary
ASCII declarations. Check the source for unusual syntax, sections, generated
obligations and notation. A source excerpt carries no verification status.
The scheduler snapshot comes from `CPPL_COQ_BUILD_DIR` (default build/formal).
If a current source is missing or differs in the snapshot, navigation falls
back to approximate From CppL imports. Deleted or generated modules can make
a snapshot stale. Never use navigation results to omit verification steps.

### Compact Rocq logs

| Target | Delegates to |
|---|---|
| `make agent-rocq MODULE=ErasureCore` | `make rocq-module MODULE=ErasureCore` |
| `make agent-rocq-fast` | `make ci-fast SCOPE=formal` |
| `make agent-rocq-affected` | `make ci-affected SCOPE=formal` |
| `make agent-rocq-check` | `make coq` including the assumption audit |

The wrapper keeps the complete log and reports the first located error.
The nearby declaration is a hint from the current source. Check the log for
generated files or concurrent errors. Run native gates separately.

### Scheduler reports

Use `bash scripts/cppl-context rocq slowest --limit 10`, `rocq timing Audit`
or `rocq cache` to read coq-timing.tsv under CPPL_COQ_BUILD_DIR. The cache
summary covers only modules visited in that run. Use `make rocq-profile`
and append `--commands` to slowest or timing for command-level rows from
coq-command-timing.tsv in CPPL_COQ_PROFILE_DIR (default build/formal-profile).
Reports describe recorded runs and may predate working-tree changes.

## Measuring context size

Run `bash scripts/measure-agent-context.sh [baseline-commit]` with the spec
extractor available. Without the graph CLI only the symbol benchmark is
skipped. The baseline applies only to AGENTS.md. Document and symbol queries
use the current checkout and graph index. The script measures bytes and
estimates tokens at four bytes per token. Session costs cannot be inferred
from these samples.
