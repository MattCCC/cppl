# Incremental mathematical imports

The [release manifest](../ports/accepted.tsv) identifies 436 laws from
358 Lean, 69 Stdlib and nine MathComp declarations. Of these, 423 came
from the previous review pool and 13 were newly decoded. The entire
6,232-law library passed both independent replays across 45 headers
with zero trusted premises.

## What was checked

The input library and decoder snapshot for this selection came from
`1b1774417f8e05a38a7b0b3ec83b45855958599c`. Use the import scripts in
this directory with that input library to reproduce the selection.
The pinned environments and their extraction commands are in
[IMPORT.md](../IMPORT.md). The [archive](../backlog/batches/) records
source checksums, both executable hashes, attempts, decisions and
the digests of the original D1 record and C++L text for each candidate.

| Phase | Result |
| --- | ---: |
| Candidate declarations | 14,830 |
| Source IDs already in the library | 5,095 |
| Compared with both library views | 9,735 |
| First attempts including 161 targeted witness retries | 888 |
| Additional isolated attempts after timeouts | 18 |
| Final kernel rejections | 158 |
| Final resource limits | 23 |
| Successful candidate replays | 707 |
| Held specializations | 197 |
| Trivial statements or overlaps | 63 |
| Contradictory premises | 5 |
| Inconclusive probes at the time limit | 6 |
| Published | 436 |

The 161 witness retries yielded 155 rejections and six limits. The
historical queues overlap with this run. Never add their counts together.
The [two subsequent vector decisions](../backlog/batches/update.tsv)
use decoder commit `d1c8d1e1dd3b367f0bd98a4bb53ed006cd8c8611`. One
statement was reflexive. The other passed replay but hit a premise probe
limit. Neither entered the library.

## Run a batch

Start in the repository root with a fresh work directory. Use a fixed
pair of driver and checker binaries. Keep absolute paths accessible at
the same locations when switching between the host and a build container.

```sh
export LC_ALL=C
export CPPL_MATH_BIN="$PWD/build/dev/bin"
export CPPL_MATH_JOBS=2
export CPPL_MATH_ISOLATE=1
input="$PWD/tmp/math-input"
work=$(mktemp -d "$PWD/tmp/import.XXXXXXXX")
bash tools/math/batches/keys.sh > "$work/previous.gz"
bash tools/math/discover.sh "$input" > "$work/path"
bash tools/math/batches/prepare.sh "$(head -1 "$work/path")" "$work/plan" "$work/previous.gz"
bash tools/math/batches/replay.sh "$work/plan" "$CPPL_MATH_BIN"
bash tools/math/batches/screen.sh "$work/plan" "$work/screen"
CPPL_MATH_SECONDS=8 bash tools/math/premises.sh "$work" "$work/screen/proposed" > "$work/probe-path"
bash tools/math/batches/finish.sh "$work/plan" "$work/screen" "$(head -1 "$work/probe-path")" "$work/packet"
```

Omit the last argument to `prepare.sh` for the first pass or after a
prover change. With prior keys, only a new ID, a changed D1 row or
changed law text triggers a fresh comparison. A key can skip work but
cannot supply proof evidence. For the next iteration use
`packet/archive/keys.gz`. Retain the completed run and all worker groups.

Planning compares exact original and translated views, including local
laws. It ranks work by the number of direct proof references already in
the library. References only affect ordering. The driver constructs fresh
proofs and `cppl-recheck` checks the evidence. Each new timeout gets one
isolated retry. The default limits are five and 25 seconds. Change them
with `CPPL_MATH_SECONDS` and `CPPL_MATH_RETRY_SECONDS`. Timing can change
which attempts finish. Ordering and joins are deterministic given fixed
inputs and outcomes.

Diagnostic comparisons may fold constants, identify equal parameters
and check each direction of an equivalence. They never rewrite a law.
Premise probes ask the driver to prove false under the same assumptions.
A success blocks the candidate. A timeout blocks it too. Failure to
derive false leaves satisfiability unknown. The probe input may be a
larger previous selection only when it contains every proposal verbatim.

## Stage and validate

For a nonempty selection, stage into a new directory. This checks exact
D1 membership and hashes, regenerates both views, and rejects new
duplicate pairs. Generate attribution from the pinned source trees.

```sh
bash tools/math/batches/stage.sh "$work/plan" "$work/packet" "$input" "$work/stage"
bash tools/math/ports/general-notices.sh "$work/stage" tmp/lean-mathlib tmp/lean-4.24.0-linux > "$work/notices"
```

Review the staged headers, manifest, family pins and notices as one
change. Preserve earlier release baselines and their hashes. Run the
following checks on the assembled tree before publishing any count.

```sh
bash tools/math/batches/test.sh "$work"
bash tools/math/check-shortlist.sh "$(head -1 "$work/path")"
bash tools/math/ports/check-recovery.sh "$work/stage/render" "$input"
bash tools/math/backlog.sh verify
bash tools/math/check.sh "$CPPL_MATH_BIN/cppl" "$CPPL_MATH_BIN/cppl-recheck" "$work"
```

## Retry by reason

`bash tools/math/backlog.sh batch kernel-rejection 12 0` prints source,
short ID, original ID and partition. Replace the reason with
`resource-limit` or `probe-limit` for the separate timeout queues.
`journal.tsv.gz` has the same four columns followed by prior status,
scheduling decision, published direct references, total references,
final outcome and matching ID. The follow-up file appends the two
input digests. Join on source and short ID and verify both digests before
reusing a scheduling decision. Never promote a journal entry to a proof.
