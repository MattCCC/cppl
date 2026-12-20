#!/usr/bin/env bash
# Join complete proof jobs by key and text. Build a review pool for the
# separate premise probes. No rejected or skipped item inherits a proof.
set -euo pipefail
export LC_ALL=C
[[ $# == 2 ]] || { echo 'screen.sh PLAN OUT' >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
math=$(dirname "$here")
plan=$(realpath -e "$1")
mkdir "$2"
out=$(realpath -e "$2")
cd "$plan"
sha256sum --quiet -c schedule.sha256
sha256sum < "$math/library.ir" | cmp - library.sha256
cp checked-bin.sha256 "$out/"
cp keys.gz "$out/"
gzip -dc keys.gz | cmp - keys
for phase in fresh-run witness-run slow; do
    run=$(cat "$phase/path")
    sort "$phase/candidates" | cmp - "$run/accounted"
    { cat "$run/review"; cut -f2- "$run/rejected"; } | sort | cmp - "$run/accounted"
    if [[ $phase == fresh-run ]]; then
        awk -F '\t' '$1=="resource-limit"' "$run/rejected" | cut -f2- | cmp - slow/candidates
    fi
    # Successful rows must still belong to completed evidence groups.
    if [[ -s $run/review ]]; then
        cat "$run"/group-*.work/pending | cmp - "$run/review"
    fi
    awk -v phase="$phase" 'BEGIN{FS=OFS="\t"}
        NF==3{print phase,"replayed",$0;next}
        NF==4{print phase,$0;next}
        {exit 2}' "$run/review" "$run/rejected" >> "$out/attempts"
done
cd "$out"
touch ready
awk -F '\t' 'BEGIN{OFS=FS}
    FILENAME==ARGV[1] {
        if(NF!=8 || ($1,$2) in id)exit 2
        id[$1,$2]=$3;phase[$1,$2]=$6
        if($6=="new" || $6=="unpublished" || $6=="witness")need[$1,$2]
        next
    }
    {
        k=$3 SUBSEP $4
        if(NF!=5 || !(k in id) || seen[$1,k]++)exit 2
        if($1=="slow"){
            if(last[k]!="resource-limit" || phase[k]=="witness")exit 2
        } else {
            if(!(k in need) || ($1=="witness-run")!=(phase[k]=="witness"))exit 2
            delete need[k]
        }
        last[k]=$2
        print $3,$4,$1,$2 > "attempts.tsv"
        if($2!="replayed")next
        if(id[k]~/^(Rewritten|Exposed)(Int|Nat|Bool)[.]/){
            print $3,$4,"specialization" > "deferred"
        } else print $3,$4,$5 > "ready"
    }
    END{if(length(need))exit 2}
' "$plan/plan.tsv" attempts
touch attempts.tsv deferred
sort -o ready ready
bash "$math/native.sh" curate "$plan/base/original" "$plan/base/translated" "$math/local.txt" ready > assessment
awk -F '\t' 'FILENAME==ARGV[1]{if($3=="candidate")use[$1,$2];next}
    ($1,$2) in use{print;delete use[$1,$2]}END{if(length(use))exit 2}' assessment ready > proposed
sha256sum attempts.tsv assessment deferred proposed checked-bin.sha256 keys.gz > screen.sha256
wc -l ready proposed
