# Historical proof attempts

These files contain diagnostic results only. They are never input to
the renderer, the proof driver or the kernel. A timeout does not say
whether the law is provable. Every new import needs fresh proof evidence.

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
Use `retry-report.mjs` to compare against any current replay.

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
and all seven result directories to `node tools/math/retry-index.mjs`.
Times and resource limits can vary by machine. The index contains
neither scratch paths nor shortlist decisions.

The 16,226 cells cover 9,409 unchanged inputs, two duplicate candidates,
4,892 kernel rejections, 991 unsupported expressions, 17 timeouts and
915 successful trials. Multiple successes can refer to a single law.
The [comparison command](../README.md#retry-all-proof-presentations)
uses exact source, ID and statement hashes to compare with later runs.

## Curried implications

`curried.tsv.gz` records 352 unsuccessful alternatives from the library
at c2fee6c9. For a conclusion containing `(A && B) -> C` the experiment
tried `A -> (B -> C)` with the original guard order. Each row gives the
source, candidate ID, SHA-256 of the original C++L statement, SHA-256 of
the alternative statement and the outcome. Both hashes exclude the line
terminator. No hypotheses were rewritten. The driver rejected 339 rows
and 13 reached the ten-second limit after batch subdivision. The sweep
used four workers and batches of at most twelve declarations.

```sh
gzip -dc tools/math/backlog/experiments/curried.tsv.gz |
    awk -F '\t' '$5=="resource-limit" {print $1, $2}'
```
