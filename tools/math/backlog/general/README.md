# Lean translation queue

**Translation snapshot.** This archive records the disposition of every
declaration in the pinned Lean export. Opening it does not install a law,
link a model, load a proof or change a trust decision.
The [published library](../../README.md) has a separate manifest.

## Read a small batch

Run from the repository root with Bash, awk, gzip, xz and GNU coreutils.
Use a fresh output directory for each command. Opening the archive needs
about 250 MiB of scratch space. It checks hashes and the record counts.

```sh
bash tools/math/ports/general-store.sh open tools/math/backlog/general tmp/general
cat tmp/general/counts.tsv
head -12 tmp/general/priority.tsv
head -12 tmp/general/type-priority.tsv
bash tools/math/ports/general.sh take tmp/general stage native-syntax 50 0 tmp/native
bash tools/math/ports/general.sh take tmp/general symbol Nat.gcd 25 0 tmp/gcd
bash tools/math/ports/general.sh take tmp/general head Module 25 0 tmp/modules
bash tools/math/ports/general.sh take tmp/general reason proof-reference 25 0 tmp/proofs
bash tools/math/ports/general.sh take tmp/general id Nat.gcd_comm 1 0 tmp/one
```

The last two numbers are the limit and zero-based offset. The batch
contains an ID list, source locations, stage information and any available
statements, binders, references and first blocking nodes. Use one declaration
per translation unit while resolving models. Never supply an arbitrary
function, extra hypothesis or implicit instance to make a candidate pass.

## Snapshot

| Stage | Declarations | Meaning |
| --- | ---: | --- |
| `native-syntax` | 2,833 | Parsed without a named upstream dependency |
| `requires-model` | 89,264 | Parsed with one or more unresolved references |
| `published-source` | 1,852 | Exact source name already selected in library.ir |
| `alias` | 2,773 | Identical rendered telescope and conclusion under another name |
| `excluded` | 82 | Reflexive conclusion, copied premise or literal false premise |
| `grammar` | 1 | Parser depth limit |
| `unsupported` | 182,229 | Translation stopped at a recorded node |
| **Total** | **279,034** | Entire Lean input |

Of 92,097 parsed candidates, 67,121 come from Mathlib modules. Of those,
558 have no named dependency. Parsing checks only the grammar. The
[replay procedure](../../ports/GENERAL-REPLAY.md) checks the original
target declaration separately. The [Lean audit](../../ports/GENERAL-REPLAY.md#correspondence-with-lean)
checks type correspondence for the successful replays. An alias never
supplies proof evidence.

## Target proof checks

The compiler attempted all 2,833 declarations whose referenced operations
had target models. The independent kernel replayed proofs of **1,515**
exact C++L statements without trusted premises. In a separate check,
Lean confirmed **1,099** by definitional equality and **416** by proofs
of model equivalence. The [typed release](../../ports/GENERAL-REPLAY.md#typed-release)
includes 577 of these Laws in the public library. The 92,097 translations
above include those 577. These counts must not be added together.

| Disposition | Targets |
| --- | ---: |
| Independent replay succeeded | 1,515 |
| Kernel rejection | 564 |
| Resource limit | 225 |
| C++ semantic diagnostics | 190 |
| C++L syntax diagnostics | 337 |
| Unsupported semantics | 2 |

Comparison with the previous 4,427 Laws found 184 matching statement shapes
and 187 additional matches to earlier drafts. Another 230 proofs fall
outside the comparison grammar. The remaining 914 passed this first
screen. All 914 have [correspondence certificates](correspondence/totals.tsv).
Shape comparison alone cannot establish that two definitions are
equivalent or distinct.

The [second screen](../../ports/GENERAL-REPLAY.md#redundancy-review)
retained **625** candidates for review. Of these, 528 come from Lean
Init, 93 from Mathlib modules and four from Batteries. Across the 1,515
certificates the screen flagged 551 possible duplicates, 85 reflexive
cases and 24 parameter-use cases. It could not compare 207 expressions
without a projection and 23 with unsupported parameters. See the
[review totals](correspondence/review-totals.tsv).

The final pass selected 554 of those 625 and 23 propositional Laws
from outside the original comparison grammar. Use
`bash tools/math/backlog.sh admission` for current decisions and
`bash tools/math/backlog.sh admission kernel-rejection 5 0` for a
bounded retry list. [Trial results](admission/trial.tsv.gz) retain all
855 inputs to the last compiler trial, including overlaps with the
duplicate screen. The trial uses a later compiler than the original
snapshot. A previous proof does not override a fresh refusal.

The [verification records](checks/results.tsv.gz) and [proof batches](checks/proofs.tar.xz)
can be [checked or retried by ID](../../ports/GENERAL-REPLAY.md#archived-evidence).
The scalar GPU search exercised 171,229,228 assignments over 828
projected targets. No counterexample was found. The grid contained
no satisfying example for four guards and missed some conjunct witnesses
on 29 more. Neither sampling nor the comparison screen supplies a proof.

## Model checks

Run `bash /path/to/cppl/tools/math/ports/check-general-models.sh` inside
the compiled pinned Mathlib checkout. The command checks the source
theorems in [GeneralModels.lean](../../ports/GeneralModels.lean) and
compares the transitive source axioms of every theorem with the
[recorded dependencies](../../ports/general-bridges.tsv). No Lean axiom
is transferred into a target proof. In particular `prop-extensionality`
and `set-extensionality` require explicit source equivalences.

* `natural-graph` introduces a locally quantified natural with a checked
  unique value. The graph covers zero as well as positive inputs. A model
  under another binder stays inside its scope.
* `predicate-set` interprets a Lean set through membership, preserving
  infinite sets. The target binder is a predicate. `predicate-subtype`
  restricts the element by that predicate.
* `operation-field` represents exactly one binary function in a dictionary
  with no extra fields. `field-use` records calls through that binding.
  Custom or mismatched instances remain dependencies.
* `matrix` and `set-relation` use functions of two arguments. A
  `sized-vector` retains the exact length and element carrier.

These are translations under review. The bridge checks concern operations
and representations. Each actual use still needs its own correspondence.

## Files after opening

All tables use tab-separated fields without headers. Inputs use exact
D1 names. Byte offsets are zero-based and lengths include the newline.

* `sources.tsv` stores name, source module, start and length in the pinned
  `math-public.ir`. The complete original record carries both dependency lists.
* `index.tsv` stores name, stage, reason or unresolved symbol count, node,
  start and length in `laws.tsv`, and the set of syntax features.
* `laws.tsv` stores name and literal ASCII declaration. The translator
  assigns names in binder order. Namespace boundaries, underscores and
  non-alphanumeric bytes have distinct escapes. `Lean...` references name
  dependencies. Their level assignments are recorded on the original token.
* `binders.tsv` retains level order, formal roles and the ordered mapping
  of binder names to roles and source DAG domain indices.
* `references.tsv` stores name, local spelling, fully instantiated D1
  token and source category. `edges.tsv` deduplicates declaration-symbol pairs.
* `blocked.tsv` stores name, reason, first blocking head and DAG index.
  The original expression is still accessible by its source byte range.
* `priority.tsv` and `type-priority.tsv` give symbol, affected declarations,
  cases with this sole missing symbol, first-blocker count, category and
  module. They rank by the third and fourth columns respectively. Resolving
  one blocker can reveal another.
* `snapshot.sha256` binds the expanded tables. The archive additionally
  pins the compressed files. [Attribution and revisions](NOTICE.md)
  accompany the candidate text.

## Find related proof terms

`roots.tsv.gz` joins each parsed declaration to its stage, missing symbol
count, outer proof shape and [source dependency mask](../../ports/README.md#native-proof-terms).
These are scheduling hints. None of the recorded dependencies grant
access to a proof rule. A zero mask does not establish constructivity.

For example, 11,812 bodies have `Eq.mpr` at the head after stripping
leading lambdas and following the function side of applications.
540 of these lack a named model dependency. The index never reduces a
term, and an outer cast says nothing about the difficulty of its subproof.

```sh
bash tools/math/ports/general-proofs.sh select native-syntax constant:Eq.mpr 25 0 tmp/general tmp/casts
```

To retrieve the original terms, first prepare the audited T1 export and
the `terms.tsv` file from the linked instructions. Set `audit` to the
directory containing that summary. The index operation needs about
2.5 GB of scratch space. It checks the complete T1 and summary hashes.
Each subsequent selection verifies the pinned page table and the digest,
module and name of each requested body. Use a fresh destination.

```sh
bash tools/math/ports/general-proofs.sh index tmp/terms/lean.t1.gz tmp/general "$audit/terms.tsv" tmp/pages
head -12 tmp/pages/plan/priority.tsv
bash tools/math/ports/general-proofs.sh take tmp/pages tmp/casts/ids tmp/casts/proofs
```

The priority columns give the outer shape, the number with native syntax
and the total number of drafts. The output contains exact T1 records in
`selected.t1` and their index rows in `selected.tsv`, both in the order
of the input IDs. The selection reads only the requested body ranges.
These files are input for subsequent
proof reconstruction. Never pass them to the kernel as C++L evidence.

To refresh the scheduling metadata after a new scan, run
`general-proofs.sh plan PAGES GENERAL_RUN NEW_PLAN` and compress
`NEW_PLAN/roots.tsv` with `gzip -n -9`. Recompute `metadata.sha256`
over `roots.tsv.gz` and `module-notices.txt.gz` in that order.

## Reproduce

The translator for this snapshot is at revision `40e25bcfe`. Follow
the [pinned environments](../../IMPORT.md) and [port archive](../../ports/README.md)
instructions first. Use the same `library.ir` selection when comparing
snapshots. Its SHA-256 here is
`e39ce8b995723c4ffbe14dddd4411f99b92e4a547dc22f47d904cdda7fb86b9b`.
Put the pinned Lean and Lake on PATH. The extraction runs inside the
compiled Mathlib checkout and writes fresh files outside it.

```sh
bash tools/math/ports/general.sh extract tmp/mathlib tmp/general-meta
bash tools/math/ports/general.sh scan tmp/math-input "$run" tmp/general-meta tmp/general-full
cmp tools/math/backlog/general/snapshot.sha256 tmp/general-full/snapshot.sha256
bash tools/math/ports/general-store.sh pack tmp/general-full tmp/general-package
bash tools/math/ports/general-store.sh open tmp/general-package tmp/general-roundtrip
bash tools/math/ports/general-notices.sh tmp/general-full tmp/mathlib "$(lean --print-prefix)" |
    gzip -n -9 > tmp/general-package/module-notices.txt.gz
```

To iterate, append a batch's `ids` file to the scan command. This reuses
the existing exports and translates just those records. Duplicate decisions
in a partial scan are local to the batch. Packaging requires a complete
scan. Keep the older snapshot available for comparison.

The importer reads compiled Lean declarations and uses the existing C++L
parser. `Signatures.lean` exports formal levels and signatures of direct
dependencies. `Products.lean` distinguishes functions, logical implications,
quantification and dependent families under their original local binders.
No upstream code or assumption is added to the C++L kernel. A translation
does not transfer a Lean proof.
