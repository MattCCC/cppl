#!/usr/bin/env bash
# Single discovery slice. Use a fresh directory from the native scan. Duplicates
# are compared with the entire earlier queue before scheduling any proof.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
prior=/dev/null
if [[ -n ${3:-} ]]; then prior=$(realpath -e "$3/all-candidates"); fi
run=$(realpath -e "${2:-$(cat "${1:?directory from the native scan}/originals")}")
cd "$1"
test ! -e candidates
test -s counts.tsv
# Compare P5 against the renderer's historical mathematical tokens. These
# TSVs contain only closed, generated expressions, never C++ member syntax.
# Preserve the old input separately. This projection conveys no proof status.
if [[ ${4:-} == --ascii ]]; then
    cp "$prior" previous.tsv
    awk -F '\t' 'BEGIN{OFS=FS}
        NF!=3 || $3!~/^law math_schema_/ {exit 2}
        {gsub(/ <-> /," <==> ",$3);gsub(/ -> /," ==> ",$3);print}
    ' previous.tsv > ascii-prior.tsv
    prior=ascii-prior.tsv
elif [[ -n ${4:-} ]]; then
    exit 2
fi
bash "$here/../native.sh" lower elaboration.tsv < units.tsv > lowered.tsv
touch aliases.tsv unchanged.tsv
# Previous winners come first, even when a new alias sorts earlier.
awk -F '\t' '
    FILENAME==ARGV[1] {previous[$1,$2]=$0;next}
    ($1,$2) in previous {
        if(previous[$1,$2]!=$0)exit 2
        print > "unchanged.tsv"
        delete previous[$1,$2]
        next
    }
    {print}
    END{if(length(previous))exit 2}
' "$prior" lowered.tsv > delta
cat "$run/ready.tsv" "$prior" > reserved
awk -v queue=aliases.tsv -f "$here/../header.awk" reserved delta > joined
head -n "$(wc -l < reserved)" joined | cmp - reserved
tail -n "+$((1+$(wc -l < reserved)))" joined > candidates
cat "$prior" candidates > all-candidates
{ cut -f1,2 aliases.tsv elaboration.tsv candidates unchanged.tsv | sort; } > accounted
cut -f1,2 units.tsv | sort | cmp - accounted
wc -l units.tsv elaboration.tsv aliases.tsv unchanged.tsv candidates
