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
batch. A timeout splits the remaining batch into individual jobs. Use
`CPPL_MATH_BATCH_SIZE` (1 to 128, default 32) and `CPPL_MATH_SECONDS`
(default 3 seconds per attempt, e.g. 0.6 for a short discovery pass)
to control scheduling. Use a separate directory for each run.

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
skip identical source IDs, names and statements. Any change to a premise,
binder, model expansion or conclusion forces rescheduling. Skipped rows
remain explicitly unverified in this run. No status is inherited, even
when tool binaries match. Omit the fourth argument to retry everything.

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

The archive retains complete successful batches from the original run
and subsequent deltas. Fourteen older batch members were superseded or
became aliases. Only the exact 1,410 matches in the current snapshot are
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
gzip -dc tools/math/backlog/general/checks/results.tsv.gz |
    awk -F '\t' '$3=="kernel-rejection" && ++i<=32 {print $1}' > tmp/retry.ids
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
