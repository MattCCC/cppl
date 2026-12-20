#!/usr/bin/env bash
# Independent checks of all positive proof batches, including aliases.
# Run after review.sh and aliases.sh, using the same build of cppl-recheck.
set -euo pipefail
export LC_ALL=C
input=$(realpath -e "$1")
out=$(realpath -e "$2")
root=$(cd "$(dirname "$0")/../../../.." && pwd)
cd "$out"
mkdir audit
exec 2>audit/diagnostics
touch audit/rechecked.log
for path in replay.path retry/replay.path aliases/*/replay.path; do
    if [[ ! -s $path && $path != replay.path ]]; then continue; fi
    replay=$(cat "$path")
    for work in "$replay"/group-*.work; do
        if [[ -s $work/pending ]]; then
            echo "$work" >> audit/batches
            "$root/build/dev/bin/cppl-recheck" "$work/batch.ev" > audit/current
            cmp "$work/replay" audit/current
            cat audit/current >> audit/rechecked.log
        fi
    done
done
awk -F"'" '/^PROVEN obligation .*: law proposition / {print $2}' audit/rechecked.log |
    sort > audit/proven.names
cut -f3 proven.tsv aliases/review | awk -F'[ (]' '{print $2}' | sort | cmp - audit/proven.names
sort -cu audit/proven.names
{ cat proven.tsv aliases/review; cut -f2- failures.tsv aliases/rejected; } |
    sort | cmp - <(sort candidates.tsv)
awk -F '\t' 'BEGIN {OFS=FS}
    FILENAME=="origins.tsv" {if($1 in origin)exit 2; origin[$1]=$2; next}
    FILENAME=="shortlist.tsv" {keep[$2]=1;next}
    FILENAME=="rejected.tsv" {print $1,$2,$3,"-";next}
    {
        aliasRow=FILENAME~/^aliases\//
        ok=(NF==3)
        id=ok?$2:$3
        if (!(id in origin) || (id in keep && (!ok || aliasRow)))exit 2
        print origin[id],aliasRow?"duplicate":"candidate",ok?(id in keep?"review":"rechecked"):$1,id
        delete origin[id];delete keep[id]
    }
    END {if(length(origin) || length(keep))exit 2}' \
    origins.tsv shortlist.tsv rejected.tsv proven.tsv failures.tsv aliases/review aliases/rejected |
    sort > audit/coverage.tsv
cut -f1 audit/coverage.tsv | sort -cu
cut -f3 "$input" | sort | cmp - <(cut -f1 audit/coverage.tsv)
cut -f2,3 audit/coverage.tsv | sort | uniq -c > audit/counts
wc -l audit/coverage.tsv audit/proven.names shortlist.tsv
