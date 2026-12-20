#!/usr/bin/env bash
# Run from the repository root with a fresh OUTPUT and an existing render.
set -euo pipefail
export LC_ALL=C
family=${1:?multiset or vector}
input=${2:?D1 partition}
out=${3:?output directory}
base=${4:?render directory}
[[ $family == multiset || $family == vector ]]
bash tools/math/family.sh "$family" "$input" "$out" > "$out.tsv"
awk -v queue="$out/duplicates" -f tools/math/header.awk "$out.tsv" > "$out/candidates"
touch "$out/duplicates"
workers=4
export CPPL_MATH_BATCH_SIZE=20 CPPL_MATH_SECONDS=15
if [[ $family == vector ]]; then
    workers=8
    export CPPL_MATH_BATCH_SIZE=8 CPPL_MATH_SECONDS=5
fi
bash tools/math/parallel.sh "$out" "$workers" \
    > "$out/replay.path" 2> "$out/workers.path"
if [[ $family == vector ]]; then
    replay=$(cat "$out/replay.path")
    mkdir "$out/retry"
    awk -F '\t' '$1=="resource-limit"{print $2 "\t" $3 "\t" $4}' "$replay/rejected" |
        sort > "$out/retry/candidates"
    count=$(wc -l < "$out/retry/candidates")
    if ((count>1)); then
        if ((count<workers)); then workers=$count; fi
        CPPL_MATH_BATCH_SIZE=1 CPPL_MATH_SECONDS=25 bash tools/math/parallel.sh "$out/retry" "$workers" \
            > "$out/retry/replay.path" 2> "$out/retry/workers.path"
    elif ((count==1)); then
        CPPL_MATH_SECONDS=25 bash tests/support/bounded.sh bash tools/math/reconstruct.sh "$out/retry" \
            > "$out/retry/log" 2>&1
        head -1 "$out/retry/log" > "$out/retry/replay.path"
    fi
fi
bash tools/math/families/multiset/review.sh "$base" "$out"
