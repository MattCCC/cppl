#!/usr/bin/env bash
# Replay even the statements folded by header.awk, in separate rounds.
# Alias evidence is diagnostic only and never increases the unique count.
set -euo pipefail
export LC_ALL=C
out=$(realpath -e "$1")
root=$(cd "$(dirname "$0")/../../../.." && pwd)
cd "$root"
export CPPL_MATH_BATCH_SIZE=4 CPPL_MATH_SECONDS=6
mkdir "$out/aliases"
dir="$out/aliases"
touch "$dir/review" "$dir/rejected"
awk -F '\t' 'FILENAME==ARGV[1]{if ($3!="duplicate")exit 2;d[$2]=1;next}
    $2 in d {print;delete d[$2]}END{if(length(d))exit 2}' \
    "$out/duplicates" "$out/candidates.tsv" | sort > "$dir/input"
round=0
while [[ -s $dir/input ]]; do
    part="$out/aliases/$((++round))"
    mkdir "$part"
    awk -v queue="$part/duplicates" -f tools/math/header.awk "$dir/input" > "$part/candidates"
    comm -23 "$dir/input" "$part/candidates" > "$part/input"
    jobs=$(wc -l < "$part/candidates")
    if ((jobs>4)); then jobs=4; fi
    if ((jobs>=2)); then
        bash tools/math/parallel.sh "$part" "$jobs" > "$part/replay.path" 2> "$part/workers.path"
    else
        ((jobs==1))
        bash tests/support/bounded.sh bash tools/math/reconstruct.sh "$part" > "$part/log" 2>&1
        head -1 "$part/log" > "$part/replay.path"
    fi
    replay=$(cat "$part/replay.path")
    cat "$replay/review" >> "$out/aliases/review"
    cat "$replay/rejected" >> "$out/aliases/rejected"
    dir="$part"
done
cd "$out/aliases"
{ cat review; cut -f2- rejected; } | sort | cmp - input
wc -l input review rejected
