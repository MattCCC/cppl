#!/usr/bin/env bash
set -euo pipefail
[[ $# == 4 || $# == 5 ]] || exit 2
samples=$1 checker=$2 corpus=$3 work=$4
mkdir -p "$work"
"$samples" "$corpus" "$work" "${@:5}"
shopt -s nullglob
batches=("$work"/batch-*.wire)
(( ${#batches[@]} > 0 )) || exit 1
cases=0
for wire in "${batches[@]}"; do
    base=${wire%.wire}
    status=0
    "$checker" --test-cases "$wire" > "$base.actual" || status=$?
    if (( status > 1 )) || ! cmp -s "$base.expected" "$base.actual"; then
        echo "M5 disagreement: $base (case origins in $base.origins)" >&2
        diff -u "$base.expected" "$base.actual" >&2 || true
        exit 1
    fi
    # Cross-check exit status too; a rejected sample is a legitimate result,
    # not a reason to stop the batch before all the other samples are checked.
    expected=0
    if grep -Eq '^(REJECTED|REFUSED)' "$base.expected"; then expected=1; fi
    [[ $expected == "$status" ]] || exit 1
    cases=$((cases + $(wc -l < "$base.origins")))
done
printf '%s\n' "$cases native and extracted kernel samples compared, no disagreement"
