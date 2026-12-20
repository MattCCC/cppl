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
export CPPL_MATH_BATCH_SIZE=1 CPPL_MATH_SECONDS=12
bash tools/math/parallel.sh "$out" 8 > "$out/replay.path" 2> "$out/workers.path"
bash tools/math/families/multiset/aliases.sh "$out"
bash tools/math/families/multiset/timeouts.sh "$out"
bash tools/math/families/multiset/review.sh "$base" "$out"
bash tests/support/bounded.sh bash tools/math/families/multiset/audit.sh "$input" "$out"
