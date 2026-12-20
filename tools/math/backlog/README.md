# Mathematical import queue

Start from the repository root. The first command shows totals. The second
shows up to 12 full IDs. The last two replay small slices by reason.

```sh
bash scripts/cppl-context math --backlog
bash scripts/cppl-context math kernel-rejection --backlog
bash tools/math/backlog.sh retry proof kernel-rejection 16 0 Finset.
bash tools/math/backlog.sh retry decode type-or-instance 32 0
```

Retry accepts a stage, exact reason from [counts.tsv](counts.tsv), limit
(default 32), zero-based offset and optional case-sensitive substring of
the original ID. An optional final argument selects an exact decoder
partition. Filtering precedes pagination. Increment the offset by
the limit. Each attempt writes a fresh scratch directory, retains the
selected records, all refusals and aliases, and runs the normal batch
compiler and standalone kernel checker on surviving candidates.
Use the printed replay directory for select.sh. Review changes and
rerun full library validation before publishing. Retrying never changes
the published library or the baseline queue.

## Find likely decoder extensions

`bash tools/math/backlog.sh gaps` prints twelve groups ranked by count.
Pass a decoder partition such as `list` to restrict the ranking. Each
group contains failed decodes whose formal type has exactly one dependency
absent from all decoded types in the same partition. The columns give the
count, partition and missing symbol. A missing symbol is a clue. Instance
arguments, binder structure or other restrictions can still block a row.

Use the partition and exact symbol to rerun just that group. For example,
`bash tools/math/backlog.sh symbol lean Int.gcd 16 0` retries the first
16 matching declarations. The limit and offset work like `retry`.
Both commands check the pinned snapshot before reading type dependencies.

## Batch plan

`bash tools/math/backlog.sh plan 128 > tmp/retry.tsv` groups all failures
by stage, reason and decoder, largest groups first. Each row gives the stage,
reason, limit, offset, partition and expected number of records. Regenerate
after a queue update. Offsets refer to one snapshot only.

Run one row without reading theorem statements into context.

```sh
IFS=$'\t' read -r stage reason limit offset partition count < tmp/retry.tsv
bash tools/math/backlog.sh retry "$stage" "$reason" "$limit" "$offset" "" "$partition"
```

## Files and provenance

The two gzip files contain sorted headerless TSV with six fields per row.
They store metadata and reference the [pinned environments](../IMPORT.md).
No upstream proof object or accepted evidence is loaded from the queue.

1. Stage
2. Reason
3. Source family, one of lean, stdlib and mathcomp
4. Full declaration ID, including the specialization prefix if applicable
5. Decoder input partition
6. Canonical alias target or a dash

[records.tsv.gz](records.tsv.gz) covers the routed declarations. A
failure at decode, translate or proof stays separate from a replayed
candidate awaiting review. Alias targets include the source family.
Published rows cover imported laws only. Native local.txt laws have no
upstream import record. [deferred.tsv.gz](deferred.tsv.gz) lists names
outside the currently routed namespaces. Extend discovery for a deferred
namespace before trying to translate it. Deferred names have no proof result.

The raw D1 snapshot for the routed records is cached under
`tmp/math-backlog/<snapshot hash>.ir.gz`. On a fresh checkout restore
the seven environment files following [IMPORT.md](../IMPORT.md).
Retry will rebuild the cache from `tmp/math-input` or the directory set
by CPPL_MATH_INPUT. The snapshot hash must match. A change to routing,
the pinned environment or selection requires a new complete discovery
and replay run. Never edit compressed files or overwrite failed outcomes
by hand.

## Checks

```sh
bash tools/math/backlog.sh verify
bash tools/math/backlog.sh build REPLAY
bash tools/math/backlog.sh check REPLAY
```

Verify checks the committed hashes, unique keys and category counts.
Build joins the stages by original source and ID, requires complete
coverage and regenerates the queue. Check repeats that join and compares
the uncompressed records and snapshot hash. Use a full replay directory
for build and check. A partial retry is insufficient.
