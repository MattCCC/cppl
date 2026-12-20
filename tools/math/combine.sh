#!/usr/bin/env bash
# Join disjoint discovery batches for review. Never authorizes publication.
set -euo pipefail
export LC_ALL=C
input=$(cd "${1:?discovery directory}" && pwd)
shift
(($# >= 2)) || { echo "expected at least two replay directories" >&2; exit 2; }
run=$(mktemp -d "$input/replay.XXXXXXXX")
touch "$run/checked" "$run/review" "$run/rejected"
i=0
for part in "$@"; do
    part=$(cd "$part" && pwd)
    sort "$part/checked" | cmp - "$part/accounted"
    { cat "$part/review"; cut -f2- "$part/rejected"; } | sort | cmp - "$part/accounted"
    cat "$part"/group-??.work/pending | cmp - "$part/review"
    for work in "$part"/group-??.work; do
        # The compact index refers to immutable scratch results. Paths and
        # logs in the index are never read by check.sh or by the kernel.
        ((i < 676)) || { echo "group limit exceeded" >&2; exit 2; }
        printf -v key '%b%b' "$(printf '\\%03o' "$((97+i/26))")" "$(printf '\\%03o' "$((97+i%26))")"
        ln -s "$work" "$run/group-$key.work"
        i=$((i+1))
    done
    cat "$part/checked" >> "$run/checked"
    cat "$part/review" >> "$run/review"
    cat "$part/rejected" >> "$run/rejected"
done
sort "$run/checked" > "$run/accounted"
sort -cu "$run/accounted"
sort "$input/candidates" | cmp - "$run/accounted"
echo "$run"
