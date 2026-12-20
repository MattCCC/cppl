# P5 schema retries

These files record discovery attempts. They grant no proof status. The
[public release](../../ports/release.tsv) has its own explicit selection
and independent check. Run commands from the repository root.

`routes.tsv.gz` preserves the stage, reason, node, features and levels
of each of the 296,619 records in the pinned ports queue. The row order
is the bytewise sorted pair of source and fully qualified name. The reader
checks the snapshot and the key digest before joining the two files.
`counts.tsv` covers the entire inventory, including definitions and
previously routed declarations. A missing model is a translation gap.
It says nothing about whether the kernel can prove the statement.

```sh
cat tools/math/backlog/schemas/counts.tsv
bash tools/math/ports/residual.sh list translation rocq-sort > tmp/rocq-sort.tsv
bash tools/math/ports/residual.sh list model > tmp/model-gaps.tsv
cut -f4 tmp/model-gaps.tsv | LC_ALL=C sort | uniq -c | sort -nr | head -12
```

The first two columns identify records for `bash tools/math/ports.sh take`.
The original declaration, including all its binders, is in the pinned
environment. Never invent arguments to fill a missing model.

`attempts.tsv.gz` retains five fields per unsuccessful attempt.

| Field | Contents |
| --- | --- |
| 1 | Pass, one of `elaboration`, `prior`, `delta`, `ascii` |
| 2 | Failure category and any elaboration reason |
| 3, 4 | Source and full upstream declaration name |
| 5 | Exact original schema unit for elaboration, exact lowered Law otherwise |

The 18 overlength units never reached proof checking. There are 20 new
kernel rejections and one from the historical retry. The two historical
C++ parsing failures passed on a separate run with current implication
syntax. Their original bytes remain in the attempts file. The two
current discovery candidates in `ascii-review.tsv.gz` await selection.

```sh
mkdir -p tmp/p5-retry
gzip -dc tools/math/backlog/schemas/attempts.tsv.gz |
    awk -F '\t' '$2=="kernel-rejection"' | cut -f3- > tmp/p5-retry/candidates
bash tools/math/parallel.sh tmp/p5-retry 2
gzip -dc tools/math/backlog/schemas/attempts.tsv.gz |
    awk -F '\t' '$1=="elaboration"' | cut -f3- > tmp/p5-retry/units
bash tools/math/native.sh lower tmp/p5-retry/errors < tmp/p5-retry/units > tmp/p5-retry/lowered
```

To reconstruct a snapshot after the [scan](../../ports/README.md#p5-scalar-declarations),
supply the new replay, the exact retry of earlier rejections and the replay
of the current spellings for historical parser failures. Use fresh output
paths. Compare rebuilt snapshot digests before replacing tracked files.

```sh
bash tools/math/ports/residual.sh tmp/P5 "$replay" "$prior_retry" "$ascii_retry" tmp/p5-snapshot
cmp tmp/p5-snapshot/snapshot.sha256 tools/math/backlog/schemas/snapshot.sha256
```
