#!/usr/bin/env bash
# Retry each timed-out law on its own. Preserve both attempts and their logs.
set -euo pipefail
export LC_ALL=C
out=$(realpath -e "$1")
root=$(cd "$(dirname "$0")/../../../.." && pwd)
cd "$root"
replay=$(cat "$out/replay.path")
mkdir "$out/retry"
awk -F '\t' '$1=="resource-limit"{print $2 "\t" $3 "\t" $4}' "$replay/rejected" |
    sort > "$out/retry/candidates"
count=$(wc -l < "$out/retry/candidates")
export CPPL_MATH_BATCH_SIZE=1 CPPL_MATH_SECONDS=35
if ((count>1)); then
    jobs=8
    if ((count<jobs)); then jobs=$count; fi
    bash tools/math/parallel.sh "$out/retry" "$jobs" \
        > "$out/retry/replay.path" 2> "$out/retry/workers.path"
elif ((count==1)); then
    bash tests/support/bounded.sh bash tools/math/reconstruct.sh "$out/retry" \
        > "$out/retry/log" 2>&1
    head -1 "$out/retry/log" > "$out/retry/replay.path"
fi
