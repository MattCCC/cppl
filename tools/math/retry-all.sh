#!/usr/bin/env bash
# Persistent diagnostics for a single complete replay. No admission path.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
prior=$(cd "${1:?replay directory}" && pwd)
out=$(mktemp -d "$prior/sweep.XXXXXXXX")
echo "$out"
dirs=()
for mode in guard conditional disjunction dual logic quantified ordered; do
    bash "$here/retry.sh" "$prior" "$mode" 999999 0 > "$out/$mode" 2> "$out/$mode.log"
    dirs+=("$(head -1 "$out/$mode")")
done
bash "$here/native.sh" retry-index "$prior" "${dirs[@]}" > "$out/outcomes.tsv"
gzip -n -6 -c "$out/outcomes.tsv" > "$out/outcomes.tsv.gz"
awk -F '\t' 'NR==1{for(i=4;i<=NF;i++)name[i]=$i;next}
    {for(i=4;i<=NF;i++)count[name[i] "\t" $i]++}
    END{for(k in count)print k "\t" count[k]}' "$out/outcomes.tsv" |
    sort > "$out/counts.tsv"
cat "$out/counts.tsv" >&2
