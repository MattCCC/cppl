#!/usr/bin/env bash
# Offline measurements only. The integrator independently reviews each candidate.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
math=$(realpath -e "$here/../..")
if [[ ${1:-} == --upstream && $# == 2 ]]; then
    db=$math/backlog/ports
    (cd "$db" && sha256sum --quiet -c snapshot.sha256)
    mkdir "$2"
    cd "$2"
    gzip -dc "$db/symbols.tsv.gz" > symbols.tsv
    gzip -dc "$db/families.gz" | awk 'BEGIN{OFS="\t"} {print $1,$2,$3,$4}' > families.tsv
    gzip -dc "$db/queue.tsv.gz" | awk -F '\t' '
        NF!=12 || seen[$1 FS $2]++ {exit 2}
        {n[$1 FS $3 FS $4]++}
        END{if(NR!=296619)exit 2; for(i in n)print n[i] FS i}' | sort -rn > routes.tsv
    sha256sum "$db/snapshot.sha256" > inputs.sha256
    exit
fi
[[ $# == 4 || $# == 5 ]] || { echo "measure.sh BEFORE AFTER RENDER OUT [REPLAY]" >&2; exit 2; }
before=$(realpath -e "$1")
after=$(realpath -e "$2")
views=$(realpath -e "$3")
if [[ $# == 5 ]]; then proof=$(realpath -e "$5"); fi
for snapshot in "$before" "$after"; do
    (cd "$snapshot" && sha256sum --quiet -c snapshot.sha256)
done
cmp "$before/sources.tsv" "$after/sources.tsv"
cmp "$math/library.ir" "$views/library.ir"
mkdir "$4"
cd "$4"
for snapshot in "$before" "$after"; do
    awk -F '\t' 'FILENAME==ARGV[1] {if($2=="native-syntax")want[$1]; next}
        $1 in want {print; delete want[$1]}
        END{if(length(want))exit 2}' "$snapshot/index.tsv" "$snapshot/laws.tsv" > current
    if [[ $snapshot == "$before" ]]; then cp current previous; fi
done
awk -F '\t' 'FILENAME==ARGV[1]{old[$1]=$2; next}
    old[$1]!=$2{print}' previous current > delta.tsv
cut -f1 delta.tsv > delta.ids
awk -F '\t' 'FILENAME==ARGV[1]{now[$1];next} !($1 in now){print $1}' current previous > displaced.ids
awk -F '\t' 'BEGIN{OFS=FS}
    {split($2,a,/[ (]/); if(NF!=2 || a[2]!~/^math_Lean(Esc)?_[a-zA-Z0-9_]+$/)exit 2
     if(length($2)>2048)print $1,"header-length" > "uncompared.tsv"
     else print "lean",substr(a[2],6),$2}' delta.tsv > candidates.tsv
touch uncompared.tsv
for view in original translated typed.laws; do
    awk -F '\t' 'BEGIN{OFS=FS} {if(NF!=2)exit 2;print "library",$1,$2}' "$views/$view" |
        awk -v queue="$view.duplicates" -f "$math/header.awk" - candidates.tsv |
        awk -F '\t' '$1=="lean"' | sort > "$view.distinct"
done
comm -12 original.distinct translated.distinct | comm -12 - typed.laws.distinct > distinct.tsv
# Measure pre-existing candidates independently of source renamings.
awk -F '\t' 'BEGIN{OFS=FS} length($2)<=2048 {print "previous",$1,$2}' previous |
    awk -v queue=previous.duplicates -f "$math/header.awk" - distinct.tsv |
    awk -F '\t' '$1=="lean"' > novel.tsv
awk -F '\t' 'FILENAME==ARGV[1]{keep[$3];next} $2 in keep{print $1; delete keep[$2]}
    END{if(length(keep))exit 2}' novel.tsv delta.tsv > novel.ids
cut -f2-3 "$after/blocked.tsv" | sort | uniq -c | awk '{print $1"\t"$2"\t"$3}' |
    sort -k1,1nr -k2,3 > blockers.tsv
awk -F '\t' '
    function finish(   k) {
        if(!n)return
        groups[key]++
        for (k in family) {
            if(length(family)==1)alone[k]++
            touched[k]++
        }
        delete family
        key=""; n=0
    }
    id!=$1 {finish();id=$1}
    {key=key (n++ ? "," : "") $2; split($2,a,"."); family[a[1]]=1}
    END{
        finish()
        for(k in groups){n=split(k,parts,","); printf "%.6f\t%d\t%d\t%s\n",groups[k]/n,groups[k],n,k}
        for(k in touched)print alone[k]+0 "\t" touched[k] "\t" k > "families.tsv"
    }' "$after/edges.tsv" | sort -k1,1nr -k2,2nr -k4,4 > bundles.tsv
sort -k1,1nr -k2,2nr -k3,3 families.tsv -o families.tsv
cp "$after/priority.tsv" symbols.tsv
cp "$after/gaps.tsv" reasons.tsv
cp "$after/counts.tsv" totals.tsv
count() { printf '%s\t%s\n' "$1" "$(wc -l < "$2")" >> metrics.tsv; }
count before previous
count after current
count new_or_changed delta.tsv
count displaced displaced.ids
count not_compared uncompared.tsv
count distinct_library distinct.tsv
count distinct_new novel.tsv
if [[ -n ${proof:-} ]]; then
    (cd "$proof" && sha256sum --quiet -c completed.sha256)
    cmp "$after/snapshot.sha256" "$proof/inputs.sha256"
    cut -f1,3 "$proof/queue" | cmp - delta.tsv
    { cat "$proof/replayed"; cut -f2- "$proof/rejected"; } | sort | cmp - <(sort "$proof/queue")
    awk -F '\t' 'FILENAME==ARGV[1]{keep[$1];next} $1 in keep{print}' novel.ids "$proof/replayed" > novel-replayed.tsv
    cut -f1,2 "$proof/rejected" > rejected.tsv
    find "$proof" -type f -name 'diagnostics.*' -print0 | xargs -0 -r awk -F"'" '
        /: error \[/{msg=$3; sub(/^: /,"",msg); sub(/ at $/,"",msg); print $2 "\t" msg "\t" FILENAME}
        ' | sort > agent3.tsv
    cut -f2 agent3.tsv | sort | uniq -c | sort -rn > proof-reasons.txt
    count replayed "$proof/replayed"
    count rejected rejected.tsv
    count distinct_new_replayed novel-replayed.tsv
    awk -F '\t' 'FILENAME==ARGV[1]{keep[$1];next} $2 in keep{print $1}' novel.ids rejected.tsv |
        sort | uniq -c | awk '{print "distinct_new_" $2 "\t" $1}' >> metrics.tsv
fi
sha256sum "$before/snapshot.sha256" "$after/snapshot.sha256" "$math/library.ir" "$views"/{original,translated,typed.laws} > inputs.sha256
cat metrics.tsv
