#!/usr/bin/env bash
# Offline only. Compare the same rechecked statements with each library view.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")/../.." && pwd)
base=$(realpath -e "${1:?render directory}")
out=$(realpath -e "${2:?family directory}")
cd "$out"
replay=$(cat replay.path)
sort "$replay/review" > proven.tsv
for view in original translated; do
    node "$here/shortlist.mjs" "$base/$view" proven.tsv "$here/local.txt" \
        > "$view.ids" 2> "$view.log"
    sort -cu "$view.ids"
done
comm -12 original.ids translated.ids > shortlist.tsv
cut -f1 "$replay/rejected" | sort | uniq -c > rejection-counts
wc -l candidates.tsv duplicates candidates proven.tsv "$replay/rejected" shortlist.tsv
