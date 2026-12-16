# cppl-dev

Utilities for projects that use **C++L - C++ with Laws**. `cppl-dev` is a client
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
so in C++17, C++20 and C++23 instead of C++20 alone. It also says whether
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

## Agent skills

[`skills/`](../../skills/README.md) teaches coding agents to write C++L. Install
the skills of the release that matches the compiler into a project:

```sh
cppl-dev skills install path/to/project claude --from=path/to/cppl/skills
cppl-dev skills update path/to/project claude --from=path/to/newer-cppl/skills
cppl-dev skills uninstall path/to/project claude
```

The client is `claude`, for `.claude/skills`, or `codex`, for `.agents/skills`.
`cppl-skills.json` beside that directory records the SHA-256 of every file
installed. A skill of the same name that is already there is never replaced, and
`update` and `uninstall` stop when an installed file was changed, added or removed.
Each command does all of its work or none of it, unless it is killed midway: what
it moved is then in a `.cppl-*` directory beside the skills.
