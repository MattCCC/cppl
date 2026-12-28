# cppl-dev

[CPPL](../../README.md) utilities for projects that use **C++L - C++ with Laws**,
the C++ language extension. `cppl-dev` is a client
of the compiler: it runs `cppl`, reads the documents it writes, and decides nothing
about a proof. It is installed beside the compiler, except on Windows.

Every command writes JSON to standard output unless it says otherwise, and exits
0 on success, 1 when it found something to review, and 2 when the command line
is wrong or the command could not be carried out.

A command that runs the compiler runs the `cppl` on `PATH`, or the one
`--cppl=<path>` names.

---

## Checking an installation

```sh
cppl-dev doctor
cppl-dev doctor --matrix --cppl=/opt/cppl/bin/cppl
```

`doctor` gives the compiler a function that keeps its contract and one that breaks
it, and exits 1 unless the first is proven and the second refused. `--matrix` does
so in C++17, C++20, C++23 and C++26. The default is C++20. It also says whether
`cppl-format`, `cppl-lsp` and `cppl-recheck` answer, beside the compiler when that
was named by a path; a missing one is reported and is no failure.

It shows that the installation works. It does not test the compiler.

## Reporting a refusal

```sh
cppl-dev reproduce src/account.cpp repro
cppl-dev minimize src/account.cpp reduced withdraw --std=c++23
```

`reproduce` writes a new directory, readable by its owner alone, with the source as
`repro.cpp`, what `cppl explain` says of it and the compiler's identity as
`diagnostics.json`, and how to run it again as `README.md`.

`minimize` first removes lines, in at most 256 compiles and two minutes,
while the obligation named stays unresolved for the same reason. The source must
compile without the files beside it and leave exactly one obligation of that name
unresolved. No single line can be left out of a result that finished within those
limits, but it need not be the smallest, nor mean what the original meant.

Nothing is uploaded. Headers and build options are not collected. Read the files
before sharing them: they can hold names, paths and code of the project.

## Trust reports

`cppl --cppl-emit-trust-report=<file>` records what one compile proved and what
that rests on ([`docs/TRUST.md`](../../docs/TRUST.md) 36). These commands read
such files, versions 1 and 2:

```sh
cppl -std=c++20 -c account.cpp -o account.o --cppl-emit-trust-report=before.json
# ... change account.cpp, and compile it again with the same options ...
cppl -std=c++20 -c account.cpp -o account.o --cppl-emit-trust-report=after.json

cppl-dev summary after.json
cppl-dev diff before.json after.json
cppl-dev badge after.json > account.svg
```

- `summary` gives the totals: claims, how many are proven, how many rest on no
  assumption, the report's own counts and its memory safety claim.
- `diff` compares whole records, so a claim that moved to another line, or that
  now rests on a trusted Law, is listed as one removed and one added. It exits 1
  when claims, trust boundaries, counts or the semantic build configuration
  differ. A difference in the compiler's revision alone is reported and is not a
  reason to review.
- `badge` writes an SVG with the number of proven claims and of unresolved
  obligations.

A report is not signed. It describes one compile, so a summary is not the
coverage of a project, a badge attests nothing, and equal reports do not show
that the sources are equal. A compile that fails writes no report: do not read
an old one in its place. To check the proofs themselves again, use
[`cppl-recheck`](../cppl-recheck/README.md).

A report is read as untrusted input: one over 8 MiB, of an unknown version, with
a member named twice or with a field that is not what it should be is refused.

## Snapshots of several units

A snapshot keeps the reports of a named set of units in one file. Name them in a
manifest; paths are relative to the directory the command runs in:

```json
[
  {"id": "account", "path": "build/account.trust.json"},
  {"id": "client", "path": "build/client.trust.json"}
]
```

```sh
cppl-dev snapshot manifest.json before.snapshot.json
# ... change the project, and compile every unit again ...
cppl-dev snapshot manifest.json after.snapshot.json
cppl-dev snapshot-summary after.snapshot.json
cppl-dev snapshot-diff before.snapshot.json after.snapshot.json
```

- `snapshot` writes a new file and never replaces one. It refuses a report that is
  missing, malformed or named twice, more than 128 units, and more than 8 MiB.
- `snapshot-summary` gives the totals of each unit.
- `snapshot-diff` compares unit by unit as `diff` does. It exits 1 when a unit was
  added, removed or changed, or when either snapshot has an unresolved obligation.

Each report is stored with its SHA-256, which shows damage and not forgery. There
is no total over units, because two units can report the same claim, and nothing
here shows that the manifest names every unit of a program or that the reports are
fresh.

## Linting

```sh
cppl-dev lint src/account.cpp src/ledger.cpp -- -Iinclude
cppl-dev lint --format=sarif src/*.cpp -- -Iinclude > cppl.sarif
cppl-dev lint --format=json --max-warnings=0 --std=c++23 src/account.cpp
```

`lint` runs `cppl check --cppl-json` on each source, one after another, and for
each source that verifies, `cppl trust-report --cppl-json` as well: a command
that verifies writes no trust report, so a unit that verifies is compiled twice.
It reports what those documents record as findings. It parses no C++L and
decides nothing about a proof: each finding restates a record of the compiler's,
under a code that keeps its meaning. What follows `--` is given to every
compile, as a build would give it.

`cppl-mcp` offers the same to a coding agent as `cppl_lint`, one source at a time
([README](../cppl-mcp/README.md)), and `cppl-lsp` shows the findings of the
document an editor holds ([README](../cppl-lsp/README.md#lint-findings)). The
rules are one library, `cppl_lint`, that all three run; it is built on every
platform, Windows included, though `cppl-dev` itself is not installed there.

It exits 0 when no finding is an error and the warnings are within the budget,
1 otherwise, and 2 when the command line, the configuration or a source is
wrong. Findings come in one order however the sources are named, and the same
inputs give the same output byte for byte.

### Rules

| Code | Level | What it reports |
| --- | --- | --- |
| `cppl.compiler.<category>` | the diagnostic's | A compiler diagnostic, under its category: `cppl-syntax`, `cpp-semantic`, `elaboration`, `unsupported-semantics`, `proof-failure`, `kernel-rejection`, `verification-interface`, `policy`, `style`, `partial-correctness`, `internal`. A category this release does not know is `cppl.compiler.other`, an error. |
| `cppl.obligation.unresolved` | error | An obligation UNRESOLVED that no diagnostic reported. |
| `cppl.claim.trusted` | warning | A claim that is TRUSTED: assumed, and proven by nothing. |
| `cppl.claim.unsafe` | warning | A claim that is UNSAFE. |
| `cppl.claim.unverified` | warning | A claim that is UNVERIFIED. |
| `cppl.claim.runtime-checked` | note | A claim established by a check at run time, not by a proof. |
| `cppl.claim.rests-on-trusted` | note | A claim PROVEN relative to trusted Laws, named as related locations. |
| `cppl.claim.rests-on-unsafe` | note | A PROVEN claim that depends on unsafe blocks. |
| `cppl.claim.unknown-status` | error | A claim whose status this release does not know: it is never read as established. |
| `cppl.contract.vacuous` | warning | A contract that holds vacuously: no path of the body returns normally. |
| `cppl.trust.unused` | warning | A trusted proposition that no proven claim of its unit rests on. A trusted memory proposition is a capability nothing rests on, and is not reported. |
| `cppl.law.unused` | note | A proven Law that no proof dependency of the linted units names. Units not linted may use it. |
| `cppl.proof.unused` | note | A proven standalone proof that no proof dependency of the linted units names. |
| `cppl.results.incomplete` | warning | The compiler reported an error that is not about an obligation, so claims may be missing. |
| `cppl.results.missing` | error | A compile wrote no results, or a unit that verifies has no trust report: it did not finish, wrote no document, or exited with a status its document contradicts. |
| `cppl.lint.suppression-unused` | warning | A suppression that matched no finding. |
| `cppl.lint.suppression-invalid` | error | A suppression comment that is malformed, names no rule, has no reason, or names a refusal. |
| `cppl.lint.not-checked` | note | Rules a run did not judge, named on line 1 of each source, so their missing findings are not read as clean. Only a run over one editor's compile states it ([cppl-lsp](../cppl-lsp/README.md#lint-findings)); `cppl-dev lint` judges every rule. |

A failed proof keeps its obligation, its goal and, when the compiler found one,
its counterexample. Its `resolution` is `counterexample` when values that
falsify the goal were found and `inconclusive` when none were: finding none
proves nothing.

A refusal stays an error. A compiler diagnostic that is an error,
`cppl.obligation.unresolved`, `cppl.claim.unknown-status`, `cppl.results.missing` and
`cppl.lint.suppression-invalid` cannot be lowered, turned off or suppressed, and a
configuration that tries is refused.

### Configuration

`--config=<file>`, or `cppl-lint.json` in the directory `lint` runs in:

```json
{
  "format": "cppl-lint-config",
  "version": 1,
  "rules": {"cppl.law.unused": "warning", "cppl.claim.runtime-checked": "off"},
  "max_warnings": 0,
  "suppressions": [
    {"rule": "cppl.contract.vacuous", "path": "src/", "subject": "never_returns",
     "reason": "throws on every path by design"}
  ]
}
```

- `rules` sets a rule's level: `off`, `note`, `warning` or `error`.
- `max_warnings` is the most warnings that still pass; `--max-warnings` overrides it.
- A suppression names a rule, optionally a `path` relative to the directory
  `lint` runs in (a file, or a directory when it ends in `/`) and a `subject`,
  and always a `reason`.

A member this release does not know is refused, not ignored.

In a source, a comment suppresses one rule on its own line and on the next:

```cpp
// cppl-lint: allow cppl.contract.vacuous -- throws on every path by design
verified int never_returns(int x)
    expects (x < 1000)
    ensures (result == 0)
{
    throw x + 1;
}
```

Comments are looked for in each source given and in each file a finding is in.
Only a `//` comment counts: the same text inside a string or raw string literal,
or inside a `/* */` comment, suppresses nothing. A comment is gone before a
macro expands, so one on a macro's definition does not reach where it is used.
A suppressed finding is still written, with its reason, to JSON and SARIF, and
counted as suppressed instead of at its level.

### Output

- `text`: `file:line:column: level: message [code]`, related locations,
  counterexample and help indented below, then the totals and the claims by status.
- `json`: a `cppl-lint` document, `version` 1: `exit_status`, `complete`,
  `summary` (counts, budget, claims by status, claims proven relative to trusted
  Laws) and `findings`, each with its `rule`, `level`, `message`, `location`,
  `related`, `subject`, `status`, `resolution`, `counterexample`, `remediation`,
  `suppressed` and `fingerprint`.
- `sarif`: SARIF 2.1.0, one run, every rule in `tool.driver.rules`, results under
  the `PROJECTROOT` base, a `cpplFinding/v1` partial fingerprint, and suppressions
  with their justification. Regions name lines and not columns: the compiler
  counts columns in bytes, and SARIF does not.

A path is shown relative to the directory `lint` runs in when the file is inside
it. A fingerprint is the SHA-256 of the code, that path, the subject and the
message and not of the line, so a finding that moves keeps it, unless its message
names a line, as some compiler messages do.

The findings are what the documents say of the units linted, and nothing more:
a clean run shows that no record the compiler wrote of them asks for attention,
not that their Laws say enough. `cppl.law.unused` and `cppl.proof.unused` see
only the units linted together.

## Agent skills

[`skills/`](../../skills/README.md) teaches coding agents to write C++L. Install
the skills of the release that matches the compiler into a project:

```sh
cppl-dev skills install path/to/project claude --from=path/to/cppl/skills
cppl-dev skills update path/to/project claude --from=path/to/newer-cppl/skills
cppl-dev skills uninstall path/to/project claude
```

The client is `claude`, for `.claude/skills`, or `codex`, for `.agents/skills`.
Only the five [application skill names](../../skills/README.md) are recognized.
Install and update copy the available `SKILL.md` files and the required
`cppl-write-code/references/patterns.md` for the writing skill. Extra regular
files are ignored. Use a complete matching pack and keep the project and source
stable during the operation. Links in a selected skill are refused.
`cppl-skills.json` beside that directory records the SHA-256 of every file
installed. A skill of the same name that is already there is never replaced, and
`update` and `uninstall` stop when an installed file was changed, added or removed.
Each command does all of its work or none of it, unless it is killed midway: what
it moved is then in a `.cppl-*` directory beside the skills.
