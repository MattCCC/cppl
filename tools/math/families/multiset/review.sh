#!/usr/bin/env bash
# Offline only. Compare the same rechecked statements with each library view.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")/../.." && pwd)
base=$(realpath -e "${1:?render directory}")
out=$(realpath -e "${2:?family directory}")
cd "$out"
replay=$(cat replay.path)
if [[ -s retry/replay.path ]]; then
    retry=$(cat retry/replay.path)
    awk -F '\t' '$1=="resource-limit"{print $2 "\t" $3 "\t" $4}' "$replay/rejected" |
        sort | cmp - "$retry/accounted"
    sort "$replay/review" "$retry/review" > proven.tsv
    awk -F '\t' '$1!="resource-limit"' "$replay/rejected" > failures.tsv
    cat "$retry/rejected" >> failures.tsv
else
    sort "$replay/review" > proven.tsv
    cp "$replay/rejected" failures.tsv
fi
{ cat proven.tsv; cut -f2- failures.tsv; } | sort | cmp - "$replay/accounted"
for view in original translated; do
    bash "$here/native.sh" shortlist "$base/$view" proven.tsv "$here/local.txt" \
        > "$view.ids" 2> "$view.log"
    sort -cu "$view.ids"
done
comm -12 original.ids translated.ids > shortlist.tsv
cut -f1 failures.tsv | sort | uniq -c > rejection-counts
wc -l candidates.tsv duplicates candidates proven.tsv failures.tsv shortlist.tsv
