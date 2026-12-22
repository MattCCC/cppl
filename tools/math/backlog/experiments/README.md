# Historical proof attempts

These files contain diagnostic results only. They are never input to
the renderer, the proof driver or the kernel. A timeout does not say
whether the law is provable. Every new import needs fresh proof evidence.

## CPU and OpenCL search at 6599d488

`screen-f24fa062.tsv.gz` records all 13,522 candidate outcomes in discovery
order. The input TSV has SHA-256
`466ee9b58cebc89d42e126ce01ebe69d395490eb7e3573db2f7a2d7e2cdb316a`.
The [screening guide](../../screen/README.md) describes the columns.
With an 18-bit budget, 6,542 entries reached the sampling threshold,
967 lacked a witness for at least one guard and 70 had no satisfying
case on the defined grid. The remaining 5,943 were outside the evaluator.
The CPU and GPU returned identical flags and first-witness indices.
The absence of a counterexample gives no proof status.

`collections-f24fa062.tsv.gz` records seven presentations for 240 new
kernel rejections. Combining earlier archives by ID and exact statement
digest avoided repeating 3,873 earlier attempts. Of the 240, 23 had a
successful presentation, 119 failed all applicable presentations, 38 had
an unresolved timeout and 60 had no applicable presentation. Twenty
additional public laws were selected across the combined history after
deduplication and fresh proof reconstruction.

To reproduce the diagnostic delta from that release, use its version
of the experiment manifest. The newer manifest includes the completed
sweep. Run the following in a checkout of 6599d488 with a replay from
that version.

```sh
set -o pipefail
history=$(mktemp "$PWD/tmp/history.XXXXXXXX")
bash tools/math/native.sh retry-history "$REPLAY" tools/math/backlog/experiments |
    gzip -n -9 > "$history"
CPPL_MATH_JOBS=8 CPPL_MATH_BATCH_SIZE=10 CPPL_MATH_SECONDS=5 \
    bash tools/math/retry-delta.sh "$REPLAY" "$history"
```

## List expansion v2

The [decision table](list-v2/selection.tsv) accounts for all 132 proposed
laws. Independent batches checked both the received and freshly translated
statements. Of those, 44 were already published, 50 were added, 14 had
equivalent forms and six had stronger or covering rules. Sixteen reduce to
projections or elementary simplifications and two only expand numerals.
The latter groups remain searchable without adding redundant public names.
The seven columns give source, short ID, disposition, related ID, full D1
name and SHA-256 of each C++L statement before and after translation,
excluding the line terminator. Related IDs are review notes and cannot
replace a proof. Another 19 laws came from the wider retry and review.

The compressed `attempts.tsv.gz` keeps 677 earlier trials by source, ID,
statement digest, original outcome, fresh outcome and any timeout retry.
The standalone replay moved from 279 to 280 successes. A longer retry
resolved one timeout as a rejection. The other 396 rejections remained.
These numbers overlap the selection. Never add them to the published total.

The six-column `queue.tsv.gz` keeps every original discovery outcome,
including the 7,009 unverified candidates and their short IDs. Its other
rows follow the main queue schema. The sorted source D1 rows must match
`source.sha256`, including all proof references. With the decoder at
`ca1550ae`, all 40,067 records still match. The integration run produced
the following destinations in the shared queue.

| Original stage | Published | Review | Proof failure or limit | Alias | Decode | Translate |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Candidate (7,009) | 2,384 | 2,757 | 1,839 | 28 | 0 | 1 |
| Decode (29,672) | 135 | 198 | 504 | 546 | 28,227 | 62 |
| Translate (441) | 0 | 0 | 0 | 0 | 0 | 441 |
| Alias (2,945) | 26 | 0 | 0 | 2,919 | 0 | 0 |

Use the live report for subsequent revisions. Run from the repository root.
Extraction below emits the exact current candidate rows for a fresh replay.
It fails if any selected statement changed. A full handoff check compares
the original D1 subset, all 132 current replay rows and the public targets.

```sh
bash tools/math/handoff.sh coverage
run=$(mktemp -d "$PWD/tmp/packet.XXXXXXXX")
bash tools/math/handoff.sh extract "$DISCOVERY" > "$run/candidates"
bash tools/math/parallel.sh "$run" 4
bash tools/math/handoff.sh check "$FULL_REPLAY"
```

To audit another copy of this historical packet, use a fresh destination.
The capture command reads data only. It never executes a packet script.
Supply the six relevant directories after the v2 root in the order shown.
The decisions are the first four fields of the reviewed table.

```sh
cut -f1-4 tools/math/backlog/experiments/list-v2/selection.tsv > "$run/plan"
bash tools/math/handoff.sh capture "$V2" "$DISCOVERY" "$ORIGINAL_677" \
    "$REPEATED_677" "$RETRY_TIMEOUT" "$RECEIVED_132" "$CURRENT_132" \
    "$run/plan" "$run/archive"
```

## Compiler replay

`dev-replay.tsv.gz` records a second pass over all 3,750 rejections from
the 3,311-law selection. The columns give the source, ID, SHA-256 of
the exact UTF-8 declaration without its newline, old status and new status.
The second pass used the Linux CI build including automation change
`5d7cb391`, with eight workers, 20 candidates per initial batch and a
six-second limit per split. All 86 passes had previously failed kernel
replay. A further 3,462 failed kernel replay, 189 reached the limit, 11
used unsupported semantics and two failed C++ semantic checks. Match
the digest before retrying an ID. The results describe that compiler
snapshot only.

The follow-up file `collections-dev.tsv.gz` uses the same keys for the 31
collection candidates reviewed after that sweep. All passed the original
replay. A fresh build rejected three (`Vector.mapIdx_set`,
`Vector.mapIdx_setIfInBounds` and `Vector.mapFinIdx_singleton`). They remain
outside the published library. To extract their retry IDs, run

```sh
gzip -dc tools/math/backlog/experiments/collections-dev.tsv.gz |
  awk -F '\t' '$5 == "kernel-rejection" {print $1 "\t" $2}'
```

## Multisets and vectors

`multiset.tsv.gz` records 158 initial retries. Alternative forms passed for
25, failed for 78 and left 54 unchanged. One reached the time limit.
`vector.tsv.gz` records 103 retries on an earlier decoder. Of those, 21
passed, 54 failed, 12 had no applicable form and 16 hit resource limits.
The integrated selection retains 40 alternative forms across the two
families after screening for duplicates and redundant statements.
Use the current backlog for exact retry IDs because the translations
have changed since these experiments.

## Dictionary lookup

`dictionary.tsv.gz` records six kernel failures before changing how
optional payload equality is guarded. Five passed an alternative form.
`dictionary-branch.tsv.gz` records a further failure after branching on
the first lookup. The retry modes found no applicable change. Testing
absence at the insertion key and branching on both lookups allowed all
85 distinct candidates to pass fresh replay. Both archives describe
older expressions and are retained for diagnosis.

## Quantifier positions and scalar predicates

The probes in `quantifier-probes.tsv.gz` started from rejections at
7df3b9e0. The columns give the trial, source, ID, original law digest,
trial law digest and outcome. Each digest is SHA-256 of the UTF-8 law
without a trailing newline. Join on source, ID and the original digest
before retrying a current rejection. Each split batch had five seconds.

| Parameter exposed | Tried | Passed | Resource limit | Kernel rejection |
| --- | ---: | ---: | ---: | ---: |
| Universal variable in the goal | 311 | 0 | 28 | 283 |
| Existential witness in a leading premise | 85 | 3 | 13 | 69 |

Two of the three passing statements had the same conclusion under
different length bounds. Only the more general bound was selected.
The supported offset transformation and its negative tests cover the
retained cases. The diagnostic probes also tried other binder types.

`regularity.tsv.gz` records the seven standard retry modes on 17 new
scalar rejections. One candidate passed with an alternative proof form,
one had no applicable change and 15 failed. The passing statement
repeats a nonzero product condition with its factors exchanged.

## Partial lookups and composition

The first two sweeps used different presentations of lookup results.
The last two added composition and exposed universal conclusion variables
as law parameters. All had a five-second split batch limit. Counts describe
separate attempts and can overlap across sweeps.

| Archive | Tried | Passed | No applicable change | Timeout | Failed |
| --- | ---: | ---: | ---: | ---: | ---: |
| lookup.tsv.gz | 12 | 4 | 2 | 0 | 6 |
| lookup-iff.tsv.gz | 10 | 0 | 6 | 0 | 4 |
| map-functions.tsv.gz | 24 | 2 | 7 | 1 | 14 |
| map-points.tsv.gz | 10 | 1 | 2 | 2 | 5 |

## Finite intervals

The interval decoder sweep after f34df8bb retried 36 additional rejections
with a five-second split batch limit. In `finite-intervals.tsv.gz`, 19
had a passing presentation, two had no applicable change and 15 failed.
Only three passed the subsequent presentation and duplicate filters.

## Operators, images and optional values

These incremental sweeps use a five-second limit per split batch.
Each row classifies distinct statements in one sweep. Retry counts can
include earlier IDs whose translation changed.

| Archive | Tried | Passed | No applicable change | Timeout | Failed |
| --- | ---: | ---: | ---: | ---: | ---: |
| operators.tsv.gz | 20 | 2 | 4 | 0 | 14 |
| images.tsv.gz | 46 | 1 | 0 | 2 | 43 |
| optional.tsv.gz | 35 | 1 | 2 | 4 | 28 |
| optional-branches.tsv.gz | 12 | 8 | 0 | 0 | 4 |

## Arrays and Boolean order

The sweep at ceccef8f retried 94 additional rejections with a five-second
limit per split batch. In `arrays.tsv.gz`, 21 had a passing presentation,
23 had no applicable change, three timed out without a success and 47
failed. A successful presentation can still duplicate a published law.

## Order and divisibility

`ordered-sets.tsv.gz` records 164 rejected translations at d13ea9b1.
Sixteen had a successful presentation, ten timed out without a success
and the other 138 failed. `divisibility.tsv.gz` adds 343 rejections
after strict implicit quantifiers and signed gcd and lcm expansion.
Forty-six had a passing presentation, 37 had no applicable change, six
timed out without a success and 254 failed. The probes used a five-second
batch limit with recursive splitting. Rerun without a limit to investigate
the resource cases.

## Indices and intervals

`indices.tsv.gz` covers 65 additional rejections at 6dc75d93. One
alternative passed, 62 failed all applicable rewrites and two had
no applicable form. None passed the selection filters.

## Sets, maps and list applications

`maps.tsv.gz` records 218 changed or new rejections through 419892fa,
before the additional guard and quantifier selections. Seven proof
presentations produced 1,526 outcomes. At least one presentation passed
for 26 declarations. Five had no applicable rewrite, three timed out
without a success and 184 failed every applicable presentation.

## Scalar quantifiers and parity

`scalar-quantifiers.tsv.gz` contains 276 additional kernel rejections
after ca52820e and the parity and divisibility decoder changes. The
baseline precedes the five presentation changes and List Nat dispatch
in this slice. Thirteen had a successful retry and 29 had no
applicable rewrite. The other 234 failed all
applicable presentations. Each entry carries the SHA-256 of the precise
original statement. Six workers ran with a 25 second limit per batch.
Use `bash tools/math/native.sh retry-report` to compare against any current replay.

## Incremental retries

`b626ef49.tsv.gz` records the 250 additional kernel rejections at b626ef49
compared with ef108f55. Each has seven diagnostic outcomes. Of the 250,
42 passed at least one presentation, 58 had no alternative presentation
and 150 failed. These results have no proof status in the public library.
For reproduction use the b626ef49 replay with the retry-delta.sh command
below and the scripts in this revision.

```sh
db=tools/math/backlog/experiments
delta=$(CPPL_MATH_JOBS=4 CPPL_MATH_SECONDS=25 bash tools/math/retry-delta.sh "$replay" "$db/ef108f55.tsv.gz")
bash tools/math/retry-merge.sh "$replay" "$db/ef108f55.tsv.gz" "$delta/outcomes.tsv.gz"
```

## Seven proof presentations

`ef108f55.tsv.gz` uses the 2,318 kernel rejections from the ef108f55
intake as its baseline. The seven transformations are those available
at 3309ffeb. Each transformation ran on that same baseline with four
workers and a 25 second timeout per batch. The quantified and ordered
passes used batches of 16, the others 128. To rerun, follow the intake
instructions at ef108f55, then use the seven modes of `retry.sh` from
3309ffeb with limit 10000 and offset 0. Pass the original replay path
and all seven result directories to `bash tools/math/native.sh retry-index`.
Times and resource limits can vary by machine. The index contains
neither scratch paths nor shortlist decisions.

The 16,226 cells cover 9,409 unchanged inputs, two duplicate candidates,
4,892 kernel rejections, 991 unsupported expressions, 17 timeouts and
915 successful trials. Multiple successes can refer to a single law.
The [comparison command](../README.md#retry-all-proof-presentations)
uses exact source, ID and statement hashes to compare with later runs.

## Curried implications

`curried.tsv.gz` records 352 unsuccessful alternatives from the library
at c2fee6c9. For a conclusion containing `(A && B) ==> C` the experiment
tried `A ==> (B ==> C)` with the original guard order. Each row gives the
source, candidate ID, SHA-256 of the original C++L statement, SHA-256 of
the alternative statement and the outcome. Both hashes exclude the line
terminator. No hypotheses were rewritten. The driver rejected 339 rows
and 13 reached the ten-second limit after batch subdivision. The sweep
used four workers and batches of at most twelve declarations.

```sh
gzip -dc tools/math/backlog/experiments/curried.tsv.gz |
    awk -F '\t' '$5=="resource-limit" {print $1, $2}'
```
