# Mathematical import queue

The [latest batch](../batches/README.md) records a decision for each of
14,830 candidates. Run `bash tools/math/backlog.sh batch` for counts or
`bash tools/math/backlog.sh batch kernel-rejection 12 0` for specific IDs.
The [input keys](batches/keys.gz) let subsequent runs skip unchanged rows.
The historical queues below overlap with this batch.

For the pinned Lean corpus, start with the [general translation queue](general/README.md).
It contains the parsed declarations and the first missing model or syntax
case for the other inputs. Use `general.sh take` to select by symbol or ID.
Use `bash tools/math/backlog.sh general` for current target replay counts
and `bash tools/math/backlog.sh general kernel-rejection 12 0` for the
first twelve affected IDs. See [independent replay](../ports/GENERAL-REPLAY.md)
for running only a selected batch.

For the [whole-corpus port](../ports/README.md), use
`bash tools/math/ports.sh counts`, `symbols 12` or `find NAME`.
The separate queue includes every original declaration, even when
the decoder cannot yet produce a complete C++L statement.

For schema diagnostics and the exact failed inputs from P5, use the
[separate schema queue](schemas/README.md). List a specific gap with
`bash tools/math/ports/residual.sh list translation rocq-sort`. The output
is intended for batch tools. Use a count or a bounded sample for review.

## Replaying the original proof queue

The [recovery ledger](recovery/counts.tsv) covers all 4,427 original proof
refusals. The first run reconstructed 1,311 proofs. All 3,116 failures
received another attempt. The later runs reconstructed another 216 proofs.
Of the 1,527 successful targets, the library admitted [792](../ports/recovered.tsv).
The other 735 include 171 source declarations already published, 374
equivalent statements and 20 conclusions available with fewer premises.
The ledger keeps its original `review` status for the selected 792.
The public library checks their evidence afresh.

The unresolved rows comprise 2,410 kernel rejections, 477 resource limits,
11 unsupported semantics and two C++ semantic diagnostics. A resource
limit makes no claim about validity. Query the compact ledger before
opening any replay files.

```sh
bash tools/math/backlog.sh recovery
bash tools/math/backlog.sh recovery kernel-rejection 10 0
bash tools/math/backlog.sh proof-input tmp/proof-input
CPPL_MATH_JOBS=4 CPPL_MATH_SECONDS=5 bash tools/math/proof-retry.sh run \
    tmp/proof-input build/dev/bin tmp/fin-retry \
    tools/math/backlog/recovery/outcomes.tsv.gz kernel-rejection fin
```

Omit the partition to run the entire reason. Omit the ledger and reason
as well to schedule the whole historical queue. A timeout in this mode
isolates the remaining rows immediately. The standard replay path
still checks the complete evidence and names for every successful batch.
The optional `collect` mode joins complete runs from existing replay
directories and rechecks the evidence. Use `subset` with a single replay
for a delta. For those modes supply the original compiler and checker
directory. The tool records their hashes. A replay directory alone cannot
authenticate which driver generated it.

```sh
bash tools/math/proof-retry.sh run tmp/proof-input build/dev/bin tmp/full
bash tools/math/proof-retry.sh run tmp/proof-input build/dev/bin tmp/slow \
    tmp/full/outcomes.tsv.gz resource-limit
bash tools/math/proof-report.sh tmp/proof-input tmp/report tmp/full tmp/slow
```

Only schedule the second command if there are timeouts. The report
requires one complete initial run followed by zero or more retries
of failures. It checks full identifiers, source environment, partition,
original reason and statement digest. It compares all successes in
a fixed order against both public views and local laws. Results depend
on the selected binaries, resource limits and library revision. A new
report will detect the already published declarations in this release.

Check the archived transitions and their failure controls with
`bash tools/math/backlog/test-recovery.sh tmp`. Use
`bash tools/math/ports/check-recovery.sh RENDERED tmp/math-input` after
rendering to compare all 792 selected D1 records byte for byte with the
pinned environments. Both views must reproduce the selected text.
The counts and selections describe the library immediately before this
release. The exact predecessor digest is in `library.sha256`.

The twelve columns of `outcomes.tsv.gz` are source, short ID, full ID,
partition, historical reason, statement SHA-256 without its newline,
result, original comparison and match, translated comparison and match,
and evidence SHA-256 or a dash. `history.tsv.gz` prefixes each attempt
with the run number. `builds.tsv` and `builds-by-law.tsv.gz` identify
the tools and final attempt for each row. The original [queue](records.tsv.gz)
remains unchanged. The ledger only schedules work. It cannot grant a Law.

### Separate model queue

[Model refusals](recovery/model-refusals.tsv) records 19 failures from
a separate 99-row typed trial with the tools in run 6. Each row gives
the Lean ID, reason and SHA-256 of the precise C++L statement without
its newline. There were 18 syntax diagnostics and one kernel rejection.
The remaining 80 target replays include 78 former aliases. None of this
trial contributes to the recovery count. Use the first column as an ID
file for [typed replay](../ports/GENERAL-REPLAY.md) against a new scan.
Recompare the digest before attributing an outcome to the original text.

## Retry all proof presentations

[Historical attempts](experiments/README.md) include a complete sweep
and a separate log of unsuccessful experiments.

Use the replay path from intake. This sweep reruns only kernel rejections
and writes diagnostics under the replay directory. It does not update
published laws, admission manifests or the main queue.

```sh
out=$(CPPL_MATH_JOBS=4 CPPL_MATH_SECONDS=25 bash tools/math/retry-all.sh "$replay")
cat "$out/counts.tsv"
gzip -dc "$out/outcomes.tsv.gz" | awk -F '\t' '$4=="passed"{print $1,$2}' | head
```

Start with a combined history of matching attempts across the archived
seven-presentation sweeps. This avoids repeating work after a decoder
change. The last matching record in the checksum manifest wins as a whole.

```sh
set -o pipefail
history=$(mktemp "$PWD/tmp/history.XXXXXXXX")
bash tools/math/native.sh retry-history "$replay" tools/math/backlog/experiments |
    gzip -n -9 > "$history"
bash tools/math/native.sh retry-report "$history" "$replay"
```

For fast supplementary diagnostics, use the
[CPU and GPU counterexample search](../screen/README.md).
The delta selects new IDs and changed statement hashes. Merge keeps only
exact matches for this replay. Missing or overlapping outcomes fail the
merge. Save the resulting path as the next history input.

```sh
delta=$(CPPL_MATH_JOBS=4 CPPL_MATH_SECONDS=25 bash tools/math/retry-delta.sh "$replay" "$history")
if test -s "$delta/outcomes.tsv.gz"; then
    history=$(bash tools/math/retry-merge.sh "$replay" "$history" "$delta/outcomes.tsv.gz")
fi
```

Each row contains the source, short ID, SHA-256 of the original C++L
statement and the outcomes for guard, conditional, disjunction, dual
logic, quantified and ordered, in that order. The collector checks that every mode saw the
same complete input and that every changed statement has exactly one
outcome. `unchanged` means the form did not produce an alternative.
Duplicate and name collision rows never enter the checker. A resource
limit is inconclusive. Keep the tool revision, compiler build and time
limit with archived results. Recompute after changes to the proof forms.

A pass records a successful exploratory replay. Use the individual
mode's `shortlist.tsv` for duplicate filtering and the normal intake and
library checks for publication. The first line of `$out/guard`, for
example, points to that mode's directory. Keep these paths outside
version control.

Compare an archived sweep with the current replay in bounded pages.

```sh
bash tools/math/native.sh retry-report "$out/outcomes.tsv.gz" "$replay"
bash tools/math/native.sh retry-report "$out/outcomes.tsv.gz" "$replay" review 32 0
```

The report groups current kernel rejections by source, ID and statement
digest. It separates `new` and `changed` inputs from identical statements.
For identical statements, `review` lists previously successful modes and
`timeout` lists inconclusive modes when none succeeded. `no-form` means
all seven transformations left the statement unchanged. The remaining
`failed` rows need a different approach. The optional arguments select
the group, limit and zero-based offset. Results are historical hints
only. Reconstruct proofs with the current tools before selecting laws.

## Decoder handoff across namespaces

The scalar survey covers 11,964 declarations in the original deferred queue. Start
with the largest groups, then replay an exact token in pages. The last
argument is optional. The fourth and fifth arguments are limit and offset.

```sh
bash tools/math/backlog.sh survey
bash tools/math/backlog.sh survey instance lean 128 0 'c:Fin'
bash tools/math/backlog.sh survey instance lean 128 128 'c:Fin'
bash tools/math/backlog.sh survey operation stdlib 32 0
```

The command prints a scratch directory. Read its short counts first.
`../selected` contains the original queue rows and `../scalar.ir` the
exact D1 records. `queue.tsv` contains new outcomes. Join by assistant
and original ID since local routing names change with the slice.
`trace.tsv` gives the local ID, reason, cursor position, last consumed
token and expected token when known. A token near the failure only
suggests where to investigate. Never whitelist an instance by spelling
alone. Inspect its elaborated type, operands, semantics and premises.

`survey.tsv.gz` stores stage, reason, source, full ID, survey ID,
duplicate target, observed token and expected token. The first six
columns identify cases even without a trace. The cache uses the hash of
the original scalar D1 stream. On a fresh checkout provide the pinned
streams in `tmp/math-input` or set `CPPL_MATH_INPUT`.

To reproduce the entire scan, run these commands from the repository root.

```sh
frontier=$(bash tools/math/backlog.sh frontier)
survey=$(bash tools/math/backlog.sh survey-check "$frontier")
CPPL_MATH_SECONDS=30 bash tools/math/parallel.sh "$survey" 4
```

After an intentional decoder change use `survey-build` in place of
`survey-check` to refresh the snapshot. Keep the existing snapshot
until the change has been reviewed. The frontier joins every deferred
identity to its pinned original. Its TSV has source, first scalar type,
count of unseen type dependencies capped at three, missing names for
one or two gaps, original ID, byte offset and byte length. The counts
compare with previously decoded types in the same assistant.

The routing adapter uses scratch names to try already supported scalar
operators independent of namespace. Only the original D1 record supplies
the statement. Survey candidates stay outside the published count, even
after replay. Integrate their real identifiers in the production mapping,
check provenance, assumptions, duplicates and semantics, then run the
normal library checks before publication.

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

## First failure in a sequence declaration

For an existing discovery directory, collect the first failed token of
each list or array translation. Keep the trace and trees in scratch.
A token marks where the decoder stopped and can be part of a larger
unsupported term. Use the original D1 record for any diagnosis.

```sh
export LC_ALL=C
work=$(mktemp -d tmp/sequence.XXXXXXXX)
awk -v routeCollections=1 -v trace="$work/trace" -v rejected="$work/rejected" \
    -f tools/math/direct.awk -f tools/math/rocq-list.awk -f tools/math/list.awk \
    "$discovery/list.ir" > "$work/translated"
awk '{split($4,t,"@"); n[$2 " " t[1]]++} END{for(k in n)print n[k],k}' \
    "$work/trace" | sort -rn | sed -n '1,12p'
```

## Find likely decoder extensions

`bash tools/math/backlog.sh gaps` prints twelve groups ranked by count.
Pass a decoder partition such as `list` to restrict the ranking. Each
group contains failed decodes with the same dependencies absent from all
decoded types in that partition. The optional third argument selects the
exact number of missing dependencies from one (default) to four. For
example, `bash tools/math/backlog.sh gaps list 2` ranks missing pairs.
The columns give the count, partition and comma-separated dependency
names in D1 order. A missing symbol is a clue. Instance
arguments, binder structure or other restrictions can still block a row.

Use the partition and exact symbol to rerun just that group. For example,
`bash tools/math/backlog.sh symbol lean Int.gcd 16 0` retries the first
16 matching declarations. The limit and offset work like `retry`.
Pass an entire group unchanged to retry multiple dependencies together.

```sh
bash tools/math/backlog.sh symbol list Inter.inter,List.instInterOfBEq_batteries 2 0
bash tools/math/backlog.sh symbol multiset Multiset.Rel 3 0
bash tools/math/backlog.sh symbol vector Vector.sum 3 0
bash tools/math/backlog.sh retry review replayed 1 0 "" vector
```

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

## Coverage by original declaration

Run `bash tools/math/backlog.sh coverage` to count each original key once.
The columns give the environment, best result, route and declaration count.
The command joins typed applications to the exact D1 proof edge, verifies
the full inventory and gives priority to published laws, then replayed
candidates, proof attempts, aliases, translation failures, decode failures
and deferred declarations. A tie favors the original route. A view is an
application or rewrite of that theorem. A published view covers only the
concrete C++L statement. The raw queue summary includes every route.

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
the eleven environment files following [IMPORT.md](../IMPORT.md).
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
