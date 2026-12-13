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
calls=0 total=0 checked=0 assumed=0 no_candidate=0 instances=0
for record in "${records[@]}"; do
    [[ -d $record && ! -L $record && -f $record/complete && ! -L $record/complete ]] || fail "incomplete verification: $record"
    read -r all candidates trusted skipped standalone batches extra < "$record/complete" || fail 'invalid completion record'
    [[ -z $extra ]] || fail 'extra completion fields'
    for n in "$all" "$candidates" "$trusted" "$skipped" "$standalone" "$batches"; do
        [[ $n =~ ^(0|[1-9][0-9]{0,8})$ ]] || fail 'invalid completion count'
    done
    printf '%s %s %s %s %s %s\n' "$all" "$candidates" "$trusted" "$skipped" "$standalone" "$batches" | cmp -s - "$record/complete" || fail 'noncanonical completion'
    (( all == candidates + trusted + skipped )) || fail 'unaccounted obligations'
    files=("$record"/*); (( ${#files[@]} == 2*batches+1 )) || fail 'missing or extra batch artifact'
    observed=0 observed_trusted=0
    for ((i=0;i<batches;i++)); do
        base="$record/batch-$i"
        for path in "$base.evidence" "$base.expected"; do [[ -f $path && ! -L $path ]] || fail "missing batch: $base"; done
        status=0
        "$root/tools/formal/replay.sh" "$base.evidence" "$emitter" "$checker" > "$work/actual" || status=$?
        # Strip only reporting names, not statuses or indices. A relative or
        # trusted status with no quoted name is malformed, not a match.
        sed -E -e 's/^(RELATIVE [0-9]+) ".+"$/\1/' -e 's/^(TRUSTED [0-9]+) ".*"$/\1/' "$work/actual" > "$work/status"
        if grep -Eq '^(RELATIVE|TRUSTED) [0-9]+$' "$work/actual"; then fail "missing trust names: $base"; fi
        expected_exit=0
        if grep -q '^REJECTED ' "$base.expected"; then expected_exit=1; fi
        if [[ $status != "$expected_exit" ]] || ! cmp -s "$base.expected" "$work/status"; then
            diff -u "$base.expected" "$work/actual" >&2 || true
            fail "reference disagreement: $base"
        fi
        count=$(awk '
            complete { bad=1; next }
            /^(PROVEN|RELATIVE|TRUSTED|REJECTED) [0-9]+$/ { if ($2!=n+0) bad=1; n++; next }
            /^COMPLETE [0-9]+$/ { if ($2!=n+0 || n==0) bad=1; complete=1; next }
            { bad=1 }
            END { if (bad || !complete) exit 1; print n+0 }
        ' "$base.expected") || fail 'bad captured native status protocol'
        observed=$((observed+count))
        count=$(grep -c '^TRUSTED ' "$base.expected" || true)
        observed_trusted=$((observed_trusted+count))
    done
    (( observed == candidates+trusted+standalone && observed_trusted == trusted )) || fail "capture count mismatch: $record"
    calls=$((calls+1)); total=$((total+all)); checked=$((checked+candidates))
    assumed=$((assumed+trusted)); no_candidate=$((no_candidate+skipped)); instances=$((instances+standalone))
done
(( checked > 0 )) || fail 'no candidate judgments compared'
printf 'M5 COMPLETE calls=%d obligations=%d checked=%d trusted=%d no_candidate=%d law_instances=%d\n' \
    "$calls" "$total" "$checked" "$assumed" "$no_candidate" "$instances"
