#!/usr/bin/env bash
# Independent native/reference observations. Fail every unexplained mismatch.
set -euo pipefail
[[ $# == 5 ]] || exit 2
producer=$1 checker=$2 emitter=$3 mode=$4 work=$5
mkdir -p "$work"
"$producer" "$mode" "$work"
shopt -s nullglob
cases=("$work"/*.wire)
(( ${#cases[@]} > 0 ))
failures=0
for wire in "${cases[@]}"; do
    expected=${wire%.wire}.expected
    status=0
    "$checker" --test-cases "$wire" > "$wire.actual" 2> "$wire.err" || status=$?
    wanted=0
    if grep -Eq '^(REJECTED|REFUSED)' "$expected"; then wanted=1; fi
    if [[ $status != "$wanted" ]] || ! cmp -s "$expected" "$wire.actual"; then
        echo "native/reference disagreement: $(basename "$wire") (exit $status, wanted $wanted)" >&2
        diff -u "$expected" "$wire.actual" >&2 || true
        cat "$wire.err" >&2
        failures=$((failures+1))
    fi
done
if [[ $mode == policy ]]; then
    "$emitter" "$work/last-representable.evidence" > "$work/canonical.wire"
    "$checker" "$work/canonical.wire" > "$work/canonical.actual"
    printf 'PROVEN 0\nCOMPLETE 1\n' | cmp -s - "$work/canonical.actual"
    status=0
    "$emitter" "$work/first-unrepresentable.evidence" > "$work/refused.wire" || status=$?
    [[ $status == 3 && ! -s $work/refused.wire ]]
    # The same valid native judgment must be observed via private transport,
    # while canonical publication still refuses it. Compare through the
    # actual capture verifier, not just the standalone private endpoint.
    record="$work/private-capture/record"
    mkdir -p "$record"
    cp "$work/first-unrepresentable.wire" "$record/batch-0.wire"
    cp "$work/first-unrepresentable.expected" "$record/batch-0.expected"
    printf 'NATIVE PROVEN 0\n' > "$record/observations"
    awk -v expected=1 -f "$(dirname "$0")/../../tools/formal/capture-inputs.awk" \
        "$work/first-unrepresentable.wire" > "$record/inputs"
    printf '1 1 0 0 0 0 1\n' > "$record/complete"
    bash "$(dirname "$0")/../../tools/formal/check-capture.sh" "$work/private-capture" "$emitter" "$checker"
fi
printf '%s native boundary observations, %s disagreements\n' "${#cases[@]}" "$failures"
(( failures == 0 ))
