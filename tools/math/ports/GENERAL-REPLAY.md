# Checking open mathematical Laws

Open the [translation queue](../backlog/general/README.md) into a fresh
directory. Use a matching build of the compiler and independent checker.
Keep work directories under `tmp`.

```sh
bash tools/math/ports/general-store.sh open tools/math/backlog/general tmp/general
bash tools/math/ports/general-screen.sh tmp/general tmp/projection
bash tools/math/ports/general-replay.sh tmp/general build/dev/bin tmp/trial
bash tools/math/ports/check-general-replay.sh build/dev/bin tmp
```

The first pass projects each parsed declaration through the general
elaborator. The typed proof route supports some cases the scalar
projection cannot represent. Projection failures go into `unsupported`
and never suppress proof attempts. For optional [counterexample search](../screen/README.md)
supply `compare` as a third argument to general-screen.sh to compare
OpenCL and CPU results byte for byte. Once validated, use `gpu`.
`screen-path` locates the results. Sampling can miss counterexamples.
Only use the original Law for proof reconstruction.

Replay checks the named dependency count against the reference table,
writes blocked names to `models.tsv` and submits every dependency-free
Law unchanged. It removes diagnosed rows and retries the remaining
batch. A timeout moves the remaining rows into a second wave of
singleton jobs. Both waves use `CPPL_MATH_REPLAY_JOBS` workers (1 to 8,
default 2). Each batch writes its own files. The final join uses batch
indices and checks every input exactly once. A failed worker prevents
completion. Use `CPPL_MATH_BATCH_SIZE` (1 to 128, default 32) and
`CPPL_MATH_SECONDS` (default 3 seconds per attempt, e.g. 0.6 for
discovery) to control scheduling. A busy host can exhaust a wall-clock
limit sooner. Use a separate directory for each run.

Each successful batch retains its source, compiler report, evidence
and independent replay output. The replay must cover exactly the
original Law names with zero trusted or conditional results. The
`replayed` table lists upstream ID, C++L name and exact text. In
`rejected` a diagnostic category or `resource-limit` precedes those
fields. A timeout says nothing about validity. Fatal errors and failed
independent replays prevent completion. These results concern only
the target statements. Publication requires the separate correspondence,
premise, duplication and library checks under SCHEMA-041 through SCHEMA-048.

## Recheck only changes

```sh
bash tools/math/ports/general-replay.sh tmp/next build/dev/bin tmp/delta tmp/trial
```

The optional fourth argument can be an earlier replay, an interrupted
run or a snapshot already scheduled separately. A stopped job skips
only rows recorded in its two result tables. Full runs and snapshots
skip identical source IDs, names and statements. For an interrupted
parallel run only batches with a completion marker are skipped. Unfinished
batches return to the queue. Any change to a premise,
binder, model expansion or conclusion forces rescheduling. Skipped rows
remain explicitly unverified in this run. No status is inherited, even
when tool binaries match. Omit the fourth argument to retry everything.

## Correspondence with Lean

The [comparison ledger](../backlog/general/correspondence/totals.tsv)
covers the 1,515 exact target replays. Lean checked 1,099 types by
conversion and 416 with explicit equality proofs. These are unpublished
candidates, including possible duplicates. No Lean proof is a C++L proof.

Use the compiled Mathlib checkout at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`
with Lean 4.24.0 at `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` on PATH.
`tmp/math-input/math-public.ir` must match [the D1 pin](../environments.sha256).
From the repository root, open the snapshot as above. The two independent
checks can run separately. Use fresh output directories.

```sh
bash tools/math/ports/general-evidence.sh tmp/general build/dev/bin/cppl-recheck tmp/target-check
bash tools/math/ports/correspond.sh tmp/general tmp/math-input tmp/mathlib tmp/comparison
cmp tmp/comparison/comparison.sha256 tools/math/backlog/general/correspondence/comparison.sha256
```

Append a file of distinct upstream IDs as the fifth argument of
`correspond.sh` for a smaller Lean run. Unknown or unreplayed IDs fail.
The subset keeps snapshot order. Its manifest covers only that subset.
The driver checks the local import headers, loads Mathlib once and
elaborates the local model files in separate sections. It visits only
the imported modules named in the selected D1 records. It never loads
a cached proof verdict.

1. [The reverse reader](../native/correspond.cpp) binds each replay to its
   exact declaration digest and the upstream byte range. It parses the
   original C++L Law and emits a closed prefix language with lexical indices.
   Levels precede term binders. Construction never reads the proof or
   the scalar projection to infer missing arguments.
2. [The Lean pass](Correspond.lean) checks the source module, encoded
   elaborated type and both direct dependency lists in the pinned environment.
   It reconstructs the target denotation, retaining the ordered telescope,
   premises, witnesses, universe parameters and total arithmetic operations.
   Mismatched binders, holes and unsupported forms cannot earn a certificate.
3. For `defeq` the kernel checks reflexivity against the equality of
   both complete propositions. For `transport` it checks the proof built
   from the [specified model rules](CorrespondModels.lean), including
   [graph witnesses](GeneralModels.lean). Model identities apply under
   binders. No global simplifier database or upstream proof search is used.
   The [total operation identities](SchemaBridges.lean) cover zero divisors
   and the distinction between Euclidean and truncating division.
4. The pass replays the upstream roots and all proof dependencies from
   an empty Lean kernel using [the extraction audit](../Extract.lean).
   Each equality certificate is then checked separately in that environment.
   The [Lean axiom list](../backlog/general/correspondence/lean-axioms)
   belongs only to the source audit. The C++L proof must still replay
   without trusted premises. Controls reject lost premises, swapped
   variables, altered quantifiers, type changes and rounding changes.

The columns of `outcomes.tsv.gz` are upstream ID, declaration SHA-256,
earlier comparison category, C++L evidence SHA-256, D1 record SHA-256,
Lean result and direct certificate dependencies. The text and record
digests exclude the newline. Private Lean helper names refer to the
reproducible pass above. The ledger records results. Regenerate the
proofs to verify them. Any change to the pinned inputs requires another
check before using those results.

## Redundancy review

Screen only the exact declarations with a correspondence certificate.
The screen uses the existing scalar projection and compares it against
both rendered forms of all 4,360 imported laws and the 67 local laws.
Projection is for triage only. Every proof remains bound to its own
original declaration.

```sh
bash tools/math/ports/correspond-review.sh tmp/general tmp/comparison tmp/comparison-review
cmp tmp/comparison-review/review.sha256 tools/math/backlog/general/correspondence/review.sha256
bash tools/math/backlog.sh correspondence
bash tools/math/backlog.sh correspondence review 25 0 > tmp/review.ids
bash tools/math/ports/correspond.sh tmp/general tmp/math-input tmp/mathlib tmp/subset tmp/review.ids
```

The query checks the archived digests, counts, ID join and evidence links.
It accepts a Lean result or a review category, a limit and a zero-based
offset. The compressed review table records the upstream ID, Lean result,
decision and the reason and suggested match for each library presentation.
A possible duplicate is held back even if only one presentation matches.
The `premise-only` filter checks parameter use in the conclusion. The
`parameter` and `no-projection` queues require a richer comparison.
`review` is a shortlist. No decision establishes novelty, transfers
another Law's proof, approves a public name or changes the library.

## Archived evidence

Use the opened catalog from above. Supply a single upstream ID to replay
only the corresponding batch. Omit it for a full check of the archive.

```sh
bash tools/math/ports/general-evidence.sh tmp/general build/dev/bin/cppl-recheck tmp/one and_and_and_comm
bash tools/math/ports/general-evidence.sh tmp/general build/dev/bin/cppl-recheck tmp/all
```

The full check binds each result to the SHA-256 of the current declaration,
matches its exact bytes to the recorded batch, checks membership and
counts, and submits each evidence file to the independent checker. The
checker validates the obligations in the evidence. Reconstruct from the
original source to check the compiler translation afresh.

The checker replays 977 evidence batches independently. Set
`CPPL_MATH_RECHECK_JOBS` from 1 to 8 to control parallelism (default 2).
One inventory pass requires a complete, duplicate-free match of all
proven names and zero failed, trusted or conditional obligations in
each batch. The archive retains 1,529 batch members. Fourteen older
members were superseded or became aliases. Only the 1,515 exact matches are
counted. No consumer may use these development records to import a Law.

The seven fields of `checks/results.tsv.gz` are upstream ID, declaration
SHA-256 without its newline, result, comparison status, matched name or
upstream ID, evidence SHA-256 and compiler SHA-256. A dash means absent.
The [totals](../backlog/general/checks/totals.tsv) include the blocked
population recorded separately in the main catalog. `checker` pins the
independent checker used for the last full replay. A driver or checker
change can alter outcomes, especially near resource limits.

For example, retry the first 32 kernel rejections without modifying their
statements. Use a fresh output directory for each batch.

```sh
bash tools/math/backlog.sh general kernel-rejection 32 0 > tmp/retry.ids
bash tools/math/ports/general-replay.sh tmp/general build/dev/bin tmp/retry tmp/retry.ids
```

An ID file must be nonempty and list distinct modelled declarations.
To rebuild the summary from a new full run and optional disjoint deltas,
pass the job directories in chronological order. Each later attempt
must retry a failed statement or supply a new one. The tool rejects
missing attempts and conflicting successes, compares against the
rendered published library and checks every assembled evidence batch.

```sh
bash tools/math/ports/general-results.sh tmp/general tmp/projection build/dev/bin/cppl-recheck tmp/summary tmp/trial
```
