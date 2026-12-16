# cppl-dev

Utilities for projects that use **C++L - C++ with Laws**. `cppl-dev` is a client
of the compiler: it reads the documents `cppl` writes and decides nothing about
a proof. It is installed beside the compiler, except on Windows.

Every command writes JSON to standard output unless it says otherwise, and exits
0 on success, 1 when it found something to review, and 2 when the command line
is wrong or the command could not be carried out.

---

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
