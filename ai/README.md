# CPPL AI Developer Toolkit

Formal verification through mathematics, proofs and laws.
Starting with C++. Built for multiple programming languages.

Free, local-first resources for application developers and coding agents.
This toolkit complements [Agent Skills](../skills/README.md); it is not a
replacement for them, a new verifier, or part of the trusted computing base.
It does not change language semantics, compiler flags, or release gates.

## 1. Give the agent the right context

Start with [llms.txt](../llms.txt), a curated repository-relative index in the
[llms.txt convention](https://llmstxt.org/). Load the developer guide and status
first, then the relevant specification and grammar sections. The status records
what is implemented; it does not redefine the normative language.

For an offline bundle, use Git and a POSIX shell in a CPPL checkout:

```sh
sh ai/generate-context.sh quick HEAD > /tmp/cppl-context.txt
sh ai/generate-context.sh full HEAD > /tmp/llms-full.txt
```

Replace `HEAD` with the exact source commit or release tag matching your
compiler. The generator reads tracked files from that commit, never a mixture
of dirty working-tree files or remote documents. `quick` contains a curated
index and selected whole skills; `full` additionally contains the authoritative
language, trust, implementation and developer references listed in the manifest.
Neither profile is a token-budget guarantee. Load the quick bundle or selected
files first; the full bundle may exceed a model's context window. Keep the
source identifiers on generated sections so an agent can cite its evidence.
The output may contain relative links originally written for the repository.

Generated bundles are not committed: a stale copy would compete with the
canonical docs. Hosting `/llms.txt` and `/llms-full.txt` on a website is a
separate deployment task; ensure links resolve at that deployment's URL and
publish from a pinned release. The repository index is usable offline today.

To take the toolkit, the skills and the documents to a machine without the
repository, export one committed revision as an archive:

```sh
sh ai/export-toolkit.sh --list
sh ai/export-toolkit.sh HEAD /tmp/cppl-toolkit.tar
git get-tar-commit-id < /tmp/cppl-toolkit.tar
```

The exporter lists individual files with `--list` and checks their Git
modes and the resulting tar inventory. Keep that list and the permitted context
entries in `generate-context.sh` in sync with public additions. The exporter refuses to
overwrite an archive. Install the compiler separately and verify the source
revision before use. The tar file is unsigned.

## 2. Verify a known baseline

With the matching CPPL compiler installed:

```sh
cppl --cppl-version
sh ai/check-examples.sh
CPPL=/absolute/path/to/cppl sh ai/check-examples.sh
```

The corpus contains seven independent acceptance/refusal pairs, four of them the
[bug showcase](showcase/README.md) with the same functions in ordinary C++. Each
positive case must have at least one reported `PROVEN` obligation and a successful
exit, with no reported `TRUSTED` or `UNRESOLVED`. Each negative case must return a nonzero
exit and report an `UNRESOLVED` obligation for the intended named claim.
These checks deliberately reject syntax-only successes, plain Clang, missing
compiler binaries and failures that do not exercise the proof system. The
positive output is not a substitute for a trust audit. These cases are small
integration probes, not a comprehensive soundness suite. If the matching
compiler cannot check a case, report that failure rather than changing the
contract or filtering the test out. Run only on a supported environment as
recorded in STATUS.md and INSTALL.md.

## 3. Start an application

Copy [starter/](starter/) into a new project (do not overwrite existing files).
It includes an application-level AGENTS.md, a small verified example, an
explicit runtime input boundary and a Makefile for proof, build and smoke tests.
It needs only the matching CPPL installation, a shell and Make. The
[CMake starter](starter-cmake/README.md) is the same application built by CMake. Install the
skills separately using their README. The template is intentionally single-unit:
for multiple translation units follow the developer guide's interface export,
import and link binding instructions instead of assuming headers prove bodies.

The agent can call the compiler itself through [`cppl-mcp`](../tools/cppl-mcp/README.md),
a local server of the Model Context Protocol, and
[`cppl-dev`](../tools/cppl-dev/README.md) installs the skills, compares trust reports
and prepares bug reports.

## 4. Evaluate agents rather than marketing claims

[`cppl-bench`](benchmark/README.md) gives an agent four small tasks with and without
the skills and judges the answers by proof and by running them.
Use [the evaluation protocol](../skills/EVALS.md) for controlled comparisons.
The executable probes here establish the toolchain baseline before starting an
agent evaluation. Record the CPPL source revision, compiler version, target,
flags, model, effort, context profile, run time, tokens if available, exact
output and trust closure. A successful build without required proof evidence
is not an agent success. Keep test prompts and scoring fixed between runs.

## 5. Maintain this toolkit

Run `sh ai/tests/self-test.sh` for offline harness tests (no CPPL executable
required). These exercise tooling using a deliberately fake compiler and are
not language conformance tests. Then run `sh ai/check-examples.sh` and the
starter's `make test` with the real compiler. Update the context manifest when
a canonical documentation path changes. Do not add a competing specification,
implicit trust, hidden runtime checks, or an AI-specific proof authority.
