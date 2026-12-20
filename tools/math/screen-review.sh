#!/usr/bin/env bash
# Rank successful, unpublished candidates. No publication or proof path.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
replay=$(realpath -e "${1:?replay}")
screen=$(realpath -e "${2:?screen directory}")
library=$(realpath -e "${3:-$here/library.ir}")
work=$(mktemp -d "$screen/rank.XXXXXXXX")
cd "$work"
sha256sum < "$replay/../candidates" | cmp - "$screen/input.sha256"
sha256sum < "$screen/results" | cmp - "$screen/results.sha256"
sort "$replay/../candidates" | cmp - "$replay/accounted"
{ cat "$replay/review"; cut -f2- "$replay/rejected"; } | sort | cmp - "$replay/accounted"
sort -cu "$replay/accounted"
mkdir base
bash "$here/render.sh" "$library" "$work/base"
for view in original translated; do
    bash "$here/native.sh" shortlist "base/$view" "$replay/review" "$here/local.txt" --decisions \
        > "$view.tsv" 2> "$view.log"
    awk -F '\t' '$3=="review"{print $1 "\t" $2}' "$view.tsv" | sort > "$view.ids"
done
comm -12 original.ids translated.ids > both
bash "$here/native.sh" screen-rank base both "$screen/results" "$replay/review" > decisions
awk -F '\t' '$3=="review"{print $1 "\t" $2}' decisions > shortlist.tsv
cut -f3 decisions | sort | uniq -c >&2
echo "$work"
