#!/usr/bin/env bash
# Read the actual final judgments observed in the test suite. An unresolved
# claim without a candidate is accounted for, never made into a proof.
set -euo pipefail
export LC_ALL=C
[[ $# == 3 ]] || exit 2
capture=$1 emitter=$2 checker=$3
root=$(cd "$(dirname "$0")/../.." && pwd -P)
fail() { echo "M5 capture: $*" >&2; exit 1; }
[[ -d $capture && ! -L $capture ]] || fail 'missing capture directory'
shopt -s nullglob dotglob
records=("$capture"/*)
(( ${#records[@]} > 0 )) || fail 'no native verification calls observed'
work=$(mktemp -d "${TMPDIR:-/tmp}/cppl-capture-check.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
calls=0 total=0 checked=0 assumed=0 no_candidate=0 instances=0 auxiliary_total=0
for record in "${records[@]}"; do
    [[ -d $record && ! -L $record && -f $record/complete && ! -L $record/complete ]] || fail "incomplete verification: $record"
    read -r all candidates trusted skipped standalone auxiliary batches extra < "$record/complete" || fail 'invalid completion record'
    [[ -z $extra ]] || fail 'extra completion fields'
    for n in "$all" "$candidates" "$trusted" "$skipped" "$standalone" "$auxiliary" "$batches"; do
        [[ $n =~ ^(0|[1-9][0-9]{0,8})$ ]] || fail 'invalid completion count'
    done
    printf '%s %s %s %s %s %s %s\n' "$all" "$candidates" "$trusted" "$skipped" "$standalone" "$auxiliary" "$batches" | cmp -s - "$record/complete" || fail 'noncanonical completion'
    (( all == candidates + trusted + skipped )) || fail 'unaccounted obligations'
    files=("$record"/*); (( ${#files[@]} == 2*batches+1 )) || fail 'missing or extra batch artifact'
    observed=0 observed_trusted=0
    for ((i=0;i<batches;i++)); do
        base="$record/batch-$i"
        [[ -f $base.expected && ! -L $base.expected ]] || fail "missing expected batch: $base"
        status=0
        if [[ -f $base.evidence && ! -L $base.evidence && ! -e $base.wire && ! -L $base.wire ]]; then
            "$root/tools/formal/replay.sh" "$base.evidence" "$emitter" "$checker" > "$work/actual" || status=$?
        elif [[ -f $base.wire && ! -L $base.wire && ! -e $base.evidence && ! -L $base.evidence ]]; then
            # Private observation only. The same document judgment runs;
            # this never publishes a canonical M6 document or a build receipt.
            "$checker" --test-cases "$base.wire" > "$work/actual" || status=$?
        else
            fail "missing or ambiguous batch: $base"
        fi
        # Compare the full native report, including each premise in order.
        expected_exit=0
        if grep -q '^REJECTED ' "$base.expected"; then expected_exit=1; fi
        if [[ $status != "$expected_exit" ]] || ! cmp -s "$base.expected" "$work/actual"; then
            diff -u "$base.expected" "$work/actual" >&2 || true
            fail "reference disagreement: $base"
        fi
        count=$(awk '
            complete { bad=1; next }
            /^(PROVEN|REJECTED) [0-9]+$/ { if ($2!=n+0) bad=1; n++; next }
            /^(RELATIVE|TRUSTED) [0-9]+ ".*"$/ { if ($2!=n+0) bad=1; n++; next }
            /^COMPLETE [0-9]+$/ { if ($2!=n+0 || n==0) bad=1; complete=1; next }
            { bad=1 }
            END { if (bad || !complete) exit 1; print n+0 }
        ' "$base.expected") || fail 'bad captured native status protocol'
        observed=$((observed+count))
        count=$(grep -c '^TRUSTED ' "$base.expected" || true)
        observed_trusted=$((observed_trusted+count))
    done
    (( observed == candidates+trusted+standalone+auxiliary && observed_trusted == trusted )) || fail "capture count mismatch: $record"
    calls=$((calls+1)); total=$((total+all)); checked=$((checked+candidates))
    assumed=$((assumed+trusted)); no_candidate=$((no_candidate+skipped)); instances=$((instances+standalone)); auxiliary_total=$((auxiliary_total+auxiliary))
done
(( checked + instances + auxiliary_total > 0 )) || fail 'no candidate judgments compared'
printf 'M5 COMPLETE calls=%d obligations=%d checked=%d trusted=%d no_candidate=%d written_checks=%d auxiliary_checks=%d\n' \
    "$calls" "$total" "$checked" "$assumed" "$no_candidate" "$instances" "$auxiliary_total"
