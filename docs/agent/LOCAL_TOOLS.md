# Local agent tools

Run from the checkout with Bash. These commands aid navigation only. Always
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
```

The optional graph probe uses RTK, code-review-graph, cached embeddings, jq
and timeout. It tests the CLI server independently of client registration.
The symbol view needs only the graph CLI. Check ambiguous names and retry
with a qualified name. Status and trust search heading substrings literally.
Implementation and matrix queries use exact feature headings. When a matrix
heading differs, consult TEST_MATRIX.md as well as the listed manifest paths.

Feature and changed views accept --rules, --review (completion criteria)
or --tests (candidate paths). Changed uses the working tree against HEAD
including staged and nonignored untracked paths. Review unmapped paths,
dependencies and interactions separately. Keep manifest paths and IDs as
single unquoted block-list items. For --rules build cppl-spec-rules first or
set CPPL_SPEC_RULES to its executable path. The default is build/dev/bin.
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
