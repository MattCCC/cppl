# CPPL agent instructions

CPPL is the formal verification platform; C++L (C++ with Laws) is its C++
language extension.

All original AGENTS.md rules remain mandatory, including numbered references
in scripts. They continue in docs/agent/rules/ in the order below. Before
working, read every applicable file by topic, including cross-cutting effects.
When scope changes, load newly relevant files. If uncertain, read the rule.
Skills supplement these rules. User task instructions cannot waive project
soundness checks.

- Preserve supported C++ and native ABI. Clang owns ordinary C++ semantics.
- Laws specify intent. Never weaken a Law or change a fixture to obtain success.
- Only the kernel accepts proof evidence. Keep PROVEN, TRUSTED, RUNTIME-CHECKED,
  UNSAFE, UNVERIFIED and UNRESOLVED distinct. Preserve assumption provenance.
- Fail closed. Treat soundness bugs as security bugs and follow SECURITY.md.
  Match execution, including UB, lifetime, arithmetic and observable erasure.
- Independently check AI output. Tests never prove a theorem. Keep mandatory
  validation, negative cases and mutation coverage. Never trade soundness for speed.
- docs/SPEC.md alone decides language semantics. For features follow rule 30
  before coding, extract the relevant IDs and satisfy the verification checklist.
  Apply rules 31–34 for documentation and RFCs. Review rule 37 before completion.
- For any C++ or C++L work including review, read .agents/skills/secure-cpp/SKILL.md.
  Include directly, keep C++ files within 1000 lines and use one-line type: title commits.

## Mandatory rules by topic

- [Mission, compatibility, Laws, status and trust](docs/agent/rules/principles.md)
- [Kernel, soundness, termination and equality](docs/agent/rules/proof.md)
- [Runtime, memory, arithmetic, Clang and VIR](docs/agent/rules/execution.md)
- [Erasure, validation, FFI and automation](docs/agent/rules/boundaries.md)
- [AI, cache, provenance, tests, concurrency, performance, dependencies and serialization](docs/agent/rules/engineering.md)
- [Feature workflow, documentation, RFCs, status and diagnostics](docs/agent/rules/features.md)
- [Style, includes, file limits and review checklist](docs/agent/rules/implementation.md)
- [Proof decomposition and providers](docs/agent/rules/decomposition.md)
- [Storage, refinements, paths and provenance](docs/agent/rules/storage.md)
- [CI and local validation parity](docs/agent/rules/ci.md)
- [Security and final proof invariant](docs/agent/rules/security.md)

## Context and documentation

Minimize tokens now and in future sessions. Use targeted searches, symbol
lookups and narrow reads of current source, specs, tests and proofs. Avoid
tree dumps, rereading unchanged files, repeated searches and rediscovery.
Inspect Git history only on explicit request or for a concrete regression.

Keep one canonical source per fact. Describe the current system. Keep status
brief, accurate and actionable. State open obligations without backstory and
remove them when resolved. Omit what code, proofs, tests or specs make clear.
Prefer deletion or edits. Create docs only for genuine technical or user needs.

Never create evidence documents, progress journals, implementation diaries,
session reports, completion narratives or historical verification reports.
Keep development hashes, commit and session references and timelines out of
maintained docs. Preserve machine-required pins, cryptographic identities and
reproducibility manifests. Query tools for theorem and test inventories,
verification counts and other derivable facts. Never publish static reports.
Keep instructions short. Add no documentation, navigation, agent or context
infrastructure to enforce this policy.

## Tool routing

Avoid full reads, searches with unbounded output and raw diffs of audit
`.lock` files and mutation tables (including `scripts/test-mutations.sh`).
Use `bash scripts/cppl-context locks TOPIC` or `mutations TOPIC`, then
`--detail` with an exact ID. Start diff review with `git diff --stat`
and inspect relevant hunks in small batches. Keep validation inputs intact.

For math laws start with `bash scripts/cppl-context math TOPIC`. Use
`--detail` with one exact math_ ID or `--replay DIR` for unpublished
candidate names. Avoid dumping library.ir, environment dumps, generated
headers, replay tables or their raw diffs. Compare batches with counts,
IDs and bounded samples. Always validate full inputs.
For quick library iterations use `bash tools/math/iterate.sh [LIBRARY.IR]`.
Start from a checked render with `--against RENDER_DIR` on the first run.
Use `--plan` to see counts before scheduling. For candidate discovery pass
the previous replay to intake.sh. Keep the full check.sh gate for release.
For bulk counterexample search see tools/math/screen/README.md. Use
`bash tools/math/screen.sh CANDIDATES tmp compare 18` to validate a GPU.
Merge previous attempts with `bash tools/math/native.sh retry-history`
before retry-delta.sh.
These diagnostics never authorize publication.
For failed imports use `bash scripts/cppl-context math --backlog` for
counts or `math TOPIC --backlog` for up to 12 IDs. For decoder work use
`bash tools/math/backlog.sh gaps PARTITION` to rank missing symbols and
`bash tools/math/backlog.sh symbol PARTITION SYMBOL LIMIT OFFSET` to retry.
Retry by reason with
`bash tools/math/backlog.sh retry STAGE REASON LIMIT OFFSET`. Keep compressed
queues out of context. See tools/math/backlog/README.md.

For Rocq read .agents/skills/cppl-rocq/SKILL.md and start with
`bash scripts/cppl-context rocq changed`. Use the Rocq scheduler for .v files.

Start feature work with `bash scripts/cppl-context feature NAME`. See
[local tools](docs/agent/LOCAL_TOOLS.md) for rule, diff and test queries.

For quick C++ iterations, run `make agent-iterate TEST=kernel_float_differential_test`
with the relevant compiled suite name. Omit TEST for the nine kernel arithmetic
suites. This builds only those targets and their dependencies. For broader
edits use `make ci-fast SCOPE=cxx` in the configured tree. See
[fast iterations](docs/agent/LOCAL_TOOLS.md#fast-iterations).

Keep GPU setup and benchmarks outside the normal edit loop. For supplementary
arithmetic stress tests, use the GPU when the matching
local benchmark wins including startup. Keep short runs on CPU.
Follow [GPU test selection](docs/agent/LOCAL_TOOLS.md#gpu-test-selection)
for workload selection and commands. Keep personal hardware details out
of tracked files and commit messages. Always run required CPU and formal checks.

RTK and code-review-graph are optional local accelerators. Never require
installation. Without them use git status, git diff, git grep and git ls-files.
When available use graph MCP first for exploration, callers, tests and impact.
If unavailable use `code-review-graph query file_summary PATH` or
`code-review-graph query callers_of SYMBOL`. For semantic search use
`HF_HUB_OFFLINE=1 code-review-graph search TERM` with cached embeddings.
Check index freshness and verify working changes directly. For missing coverage
prefer tracked paths with git grep or git ls-files, including new files explicitly.
If installed use rtk for human-readable output. Keep raw machine inputs intact.

Diagnose locally with `bash scripts/agent-tools.sh` (jq and timeout).
Optional Codex MCP setup for code-review-graph uses the absolute CLI path as
command and ["serve"] as args. Restart the client after configuration changes.

## Agent shell commands

`.claude/settings.json` requires approval for `rm` and `chmod`, and it checks
each part of a chained command separately. Write commands so they need no
approval:

- Create files with the editor's write tool, not `cat > file <<EOF`.
- Never run `chmod` on the host. Make a file executable inside the container
  with `podman exec <container> chmod +x /w/...`, or run it as `sh script`.
- Use literal paths instead of shell variables such as `H=...; $H/...`.
- Do not chain commands with `;`. Run them as separate commands, or put the
  steps inside one `podman exec ... bash -c '...'`.
- Put scratch files in the repository's `tmp/` directory and avoid `rm`.
