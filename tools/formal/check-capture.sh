#!/usr/bin/env bash
# Read the actual final judgments observed in the test suite. An unresolved
# claim without a candidate is accounted for, never made into a proof.
set -euo pipefail
export LC_ALL=C
[[ $# == 3 || $# == 4 ]] || exit 2
capture=$1 emitter=$2 checker=$3
jobs=${4-1}
[[ $jobs =~ ^[1-9][0-9]*$ ]] || exit 2
root=$(cd "$(dirname "$0")/../.." && pwd -P)
fail() { echo "M5 capture: $*" >&2; exit 1; }
[[ -d $capture && ! -L $capture ]] || fail 'missing capture directory'
shopt -s nullglob dotglob
records=("$capture"/*)
(( ${#records[@]} > 0 )) || fail 'no native verification calls observed'
processors=$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)
[[ $processors =~ ^[1-9][0-9]{0,8}$ ]] || processors=1
if (( ${#jobs} > 9 || jobs > processors )); then jobs=$processors; fi
if (( jobs > ${#records[@]} )); then jobs=${#records[@]}; fi
work=$(mktemp -d "${TMPDIR:-/tmp}/cppl-capture-check.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# Bound temporary output before a child writes it, including private cases.
bounded_output() (
    current=$(ulimit -f)
    if [[ $current == unlimited || $current -gt 131072 ]]; then ulimit -f 131072; fi
    # As in replay.sh, the extracted checker recurses through the lists
    # of a bounded document. Leave the hard stack limit intact.
    if [[ $1 == "$checker" ]]; then
        stack=$(ulimit -H -s)
        if [[ $stack == unlimited || $stack -gt 1048576 ]]; then stack=1048576; fi
        ulimit -S -s "$stack" || exit 2
    fi
    exec "$@"
)
check_record() {
    local record=$1
    [[ -d $record && ! -L $record && -f $record/complete && ! -L $record/complete ]] || fail "incomplete verification: $record"
    read -r all candidates trusted skipped standalone auxiliary batches extra < "$record/complete" || fail 'invalid completion record'
    [[ -z $extra ]] || fail 'extra completion fields'
    for n in "$all" "$candidates" "$trusted" "$skipped" "$standalone" "$auxiliary" "$batches"; do
        [[ $n =~ ^(0|[1-9][0-9]{0,8})$ ]] || fail 'invalid completion count'
    done
    printf '%s %s %s %s %s %s %s\n' "$all" "$candidates" "$trusted" "$skipped" "$standalone" "$auxiliary" "$batches" | cmp -s - "$record/complete" || fail 'noncanonical completion'
    (( all == candidates + trusted + skipped )) || fail 'unaccounted obligations'
    files=("$record"/*); (( ${#files[@]} == 2*batches+3 )) || fail 'missing or extra batch artifact'
    [[ -f $record/observations && ! -L $record/observations ]] || fail 'missing observation ledger'
    if [[ -s $record/observations ]]; then
        [[ $(tail -c 1 "$record/observations" | wc -l) -eq 1 ]] || fail 'noncanonical observation ledger'
    fi
    awk -v all="$all" -v candidates="$candidates" -v trusted="$trusted" -v skipped="$skipped" \
        -v standalone="$standalone" -v auxiliary="$auxiliary" \
        -f "$root/tools/formal/replay-names.awk" -f "$root/tools/formal/capture-observations.awk" \
        "$record/observations" > "$work/ledger" || fail 'invalid observation ledger'
    : > "$work/flattened"
    [[ -f $record/inputs && ! -L $record/inputs ]] || fail 'missing input ledger'
    if [[ -s $record/inputs ]]; then
        [[ $(tail -c 1 "$record/inputs" | wc -l) -eq 1 ]] || fail 'noncanonical input ledger'
    fi
    : > "$work/wires"
    observed=0 observed_trusted=0
    for ((i=0;i<batches;i++)); do
        base="$record/batch-$i"
        [[ -f $base.expected && ! -L $base.expected ]] || fail "missing expected batch: $base"
        status=0
        mode=()
        if [[ -f $base.evidence && ! -L $base.evidence && ! -e $base.wire && ! -L $base.wire ]]; then
            bounded_output "$emitter" "$base.evidence" > "$work/wire" || fail "cannot emit batch: $base"
        elif [[ -f $base.wire && ! -L $base.wire && ! -e $base.evidence && ! -L $base.evidence ]]; then
            # Private observation only. Use its original typed wire, not a
            # second serialization or a public evidence admission fallback.
            [[ $(wc -c < "$base.wire") -le 134217728 ]] || fail 'oversized private wire'
            cp "$base.wire" "$work/wire"
            mode=(--test-cases)
        else
            fail "missing or ambiguous batch: $base"
        fi
        [[ $(wc -c < "$work/wire") -le 134217728 && $(tail -c 1 "$work/wire" | wc -l) -eq 1 ]] || fail 'invalid batch wire'
        # Snapshot exactly what the independent checker will consume. Detect
        # ordinary mutation while checking; the host remains trusted.
        cp "$work/wire" "$work/before-wire"
        bounded_output "$checker" "${mode[@]}" "$work/wire" > "$work/actual" || status=$?
        cmp -s "$work/wire" "$work/before-wire" || fail 'batch wire changed during replay'
        [[ $status == 0 || $status == 1 ]] || fail "checker execution failed: $base (status $status)"
        [[ $(wc -c < "$work/actual") -le 134217728 && $(tail -c 1 "$work/actual" | wc -l) -eq 1 ]] || fail 'invalid batch report'
        awk -v status="$status" -v bound=0 -f "$root/tools/formal/replay-names.awk" \
            -f "$root/tools/formal/replay-report-check.awk" \
            "$work/wire" "$work/actual" || fail 'invalid batch report protocol'
        cat "$work/wire" >> "$work/wires"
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
        # Preserve status and quoted premise identities, stripping only the batch-local index.
        awk '/^(PROVEN|REJECTED|RELATIVE|TRUSTED) / { sub(/ [0-9]+/, "", $0); print }' "$work/actual" >> "$work/flattened"
        observed=$((observed+count))
        count=$(grep -c '^TRUSTED ' "$base.expected" || true)
        observed_trusted=$((observed_trusted+count))
    done
    # Report a missing or extra judgment before comparing the two sequences.
    (( observed == candidates+trusted+standalone+auxiliary && observed_trusted == trusted )) || fail "capture count mismatch: $record"
    cmp -s "$work/ledger" "$work/flattened" || fail "observation ledger differs from replay: $record"
    awk -v expected="$((candidates+trusted+standalone+auxiliary))" \
        -f "$root/tools/formal/capture-inputs.awk" "$work/wires" > "$work/actual-inputs" || fail 'invalid input framing'
    cmp -s "$record/inputs" "$work/actual-inputs" || fail "input ledger differs from replay: $record"
}

# Each verification has independent inputs. Preserve the order of its
# batches, with private scratch files and unchanged child resource limits.
# Publish a receipt only after every comparison for that verification.
check_range() {
    local lane=$1 index scratch=$work
    local work="$scratch/worker-$lane"
    mkdir "$work"
    for ((index=lane; index<${#records[@]}; index+=jobs)); do
        check_record "${records[index]}"
        printf '%d %d %d %d %d %d %d\n' "$index" "$all" "$candidates" "$trusted" \
            "$skipped" "$standalone" "$auxiliary" > "$scratch/checked-$index"
    done
}
pids=()
for ((lane=0; lane<jobs; lane++)); do
    check_range "$lane" &
    pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do
    wait "$pid" || failed=1
done
(( failed == 0 )) || fail 'verification replay failed'

# Account in the original order. Check that the input set is still the
# one enumerated before replay and that every worker supplied its results.
current=("$capture"/*)
(( ${#current[@]} == ${#records[@]} )) || fail 'capture set changed during replay'
calls=0 total=0 checked=0 assumed=0 no_candidate=0 instances=0 auxiliary_total=0
for ((index=0; index<${#records[@]}; index++)); do
    [[ ${current[index]} == "${records[index]}" ]] || fail 'capture set changed during replay'
    read -r ordinal all candidates trusted skipped standalone auxiliary extra < "$work/checked-$index" ||
        fail "missing verification receipt: $index"
    [[ $ordinal == "$index" && -n $auxiliary && -z $extra ]] || fail "invalid verification receipt: $index"
    calls=$((calls+1)); total=$((total+all)); checked=$((checked+candidates))
    assumed=$((assumed+trusted)); no_candidate=$((no_candidate+skipped)); instances=$((instances+standalone)); auxiliary_total=$((auxiliary_total+auxiliary))
done
(( checked + instances + auxiliary_total > 0 )) || fail 'no candidate judgments compared'
printf 'M5 COMPLETE calls=%d obligations=%d checked=%d trusted=%d no_candidate=%d written_checks=%d auxiliary_checks=%d\n' \
    "$calls" "$total" "$checked" "$assumed" "$no_candidate" "$instances" "$auxiliary_total"
