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

RTK and code-review-graph are independent, optional local tools. Builds,
verification and CI require neither. The diagnostic skips missing tools.
The graph probe uses cached embeddings, jq and timeout and tests the CLI
server independently of client registration. Without the graph CLI the
symbol view lists literal Git matches and cannot infer call relationships.
With the graph, check ambiguous names and retry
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

## Reproducible payload comparison

Run `bash scripts/measure-agent-context.sh [baseline-commit]` with the spec
extractor available. Without the graph CLI only the symbol benchmark is
skipped. The default revision predates routing.
Column sizes are bytes. The last column estimates before/after tokens at four
bytes per token. This is a fixed proxy, not a tokenizer or a billing report.
The startup rows compare the original file and its observed 32 KiB prefix
against the new entry point. They exclude rules loaded later by topic.
The document rows compare whole current documents against termination queries
on the same checkout. They illustrate the cost of accidental whole-file reads.
The symbol row compares three raw graph queries against the local navigator.
Results depend on the current index. Do not add these percentages together
or extrapolate them to session costs. Track command traffic separately with
`rtk gain --project`.

The initial run measured 42,537 bytes on disk, 32,768 in the injected prefix
and 4,016 after routing. The termination implementation section used 3,584
bytes and the matrix section 5,829. The ambiguous main query returned 31,266
bytes through both paths before optimizing graph output.

With jq available an ambiguous symbol now lists qualified candidates once.
The same main query fell to 1,071 bytes on that index. Without jq the raw
queries remain available. Start with `bash scripts/cppl-context changed` to
see just matching names and unmapped paths. Request details per feature
before considering a broad `changed --rules` query. Rule extraction includes
explicit cross-family IDs and the referenced TCB paragraphs from TRUST.md.
