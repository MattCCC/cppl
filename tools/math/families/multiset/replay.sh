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
CPPL_MATH_BATCH_SIZE=20 CPPL_MATH_SECONDS=15 bash tools/math/parallel.sh "$out" 4 \
    > "$out/replay.path" 2> "$out/workers.path"
bash tools/math/families/multiset/review.sh "$base" "$out"
