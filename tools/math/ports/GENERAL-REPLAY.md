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
