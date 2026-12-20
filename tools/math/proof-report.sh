#!/usr/bin/env bash
# Combine one complete sweep with disjoint or successive *failed* retries.
# This is a work queue. Publication still requires fresh evidence.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
[[ $# -ge 3 ]] || { echo 'proof-report.sh INPUT OUT FULL [DELTA ...]' >&2; exit 2; }
input=$(realpath -e "$1")
mkdir "$2"
out=$(realpath -e "$2")
shift 2
(cd "$input" && sha256sum --quiet -c input.sha256)
cp "$input/input.sha256" "$out/"
cp "$here/library.ir" "$out/library.ir"
index=0
for job in "$@"; do
    (cd "$job" && sha256sum --quiet -c results.sha256)
    cmp "$input/input.sha256" "$job/input.sha256"
    index=$((index+1))
    awk -v n="$index" 'NF!=2 || length($1)!=64 || $1~/[^0-9a-f]/ ||
        $2!=(NR==1?"cppl":"cppl-recheck") {exit 2}
        {print n "\t" $2 "\t" $1} END{if(NR!=2)exit 2}' "$job/toolchain" >> "$out/builds.tsv"
    gzip -dc "$job/outcomes.tsv.gz" | awk -v n="$index" '{print n "\t" $0}' >> "$out/history"
done
cd "$out"
# Do not inherit a prior success as the result of a new trial. Both
# comparisons below see *all* replayed statements in fixed key order.
awk -F '\t' -v jobs="$index" '
    BEGIN{OFS=FS}
    FILENAME==ARGV[4]{
        if(NF!=7 || $1!="D1")exit 2
        published[$2,$3];next
    }
    FILENAME==ARGV[1]{
        if(NF!=3 || ($1,$2) in text)exit 2
        text[$1,$2]=$3;next
    }
    FILENAME==ARGV[2]{
        if(NF!=6 || !(($3,$6) in text) || ($3,$6) in name)exit 2
        name[$3,$6]=$4;part[$3,$6]=$5;next
    }
    FILENAME==ARGV[3]{
        if(NF!=6 || $1!="proof" || ($3,$4) in prior)exit 2
        prior[$3,$4]=$2;next
    }
    {
        key=$2 SUBSEP $3
        if(NF!=13 || !(key in text) || $4!=name[key] || $5!=part[key] || $6!=prior[$2,$4] ||
           length($7)!=64 || $7~/[^0-9a-f]/ || $1<1 || $1>jobs || seen[$1,key]++ || passed[key])exit 2
        if($1==1){base[key]=$7}
        else if(!(key in base) || base[key]!=$7)exit 2
        if($13!="-"){
            if(length($13)!=64 || $13~/[^0-9a-f]/ || $9=="-" || $11=="-")exit 2
            passed[key]=1
            if((($2=="lean"?"lean":"rocq"),$4) in published){
                $8=$9=$11="same-declaration"
                $10=$12=$4
            } else print $2,$3,text[key] > "for-review"
        } else if($8!~/^(resource-limit|unsupported-semantics|kernel-rejection|cpp-semantic)$/ ||
                  $9!="-" || $10!="-" || $11!="-" || $12!="-")exit 2
        row[key]=$0
    }
    END{
        if(length(base)!=length(text) || length(name)!=length(text) || length(prior)!=length(text))exit 2
        for(k in row)print row[k]
    }
' "$input/candidates" "$input/origins" "$input/selected" library.ir history | sort -t $'\t' -k2,2 -k3,3 > latest
touch for-review
sort for-review > review
mkdir render
bash "$here/render.sh" library.ir render
for view in original translated; do
    bash "$here/native.sh" shortlist "render/$view" review "$here/local.txt" --recover > "$view.decisions"
    cut -f1,2 "$view.decisions" | cmp - <(cut -f1,2 review)
done
awk -F '\t' 'BEGIN{OFS=FS}
    FILENAME==ARGV[1]{first[$1,$2]=$3;target[$1,$2]=$4;next}
    FILENAME==ARGV[2]{second[$1,$2]=$3;other[$1,$2]=$4;next}
    $13!="-" && $8!="same-declaration" {
        k=$2 SUBSEP $3
        if(!(k in first) || !(k in second))exit 2
        $9=first[k];$10=target[k];$11=second[k];$12=other[k]
        $8=$9=="review"?$11:$9
        delete first[k];delete second[k]
    }
    {print $2,$3,$4,$5,$6,$7,$8,$9,$10,$11,$12,$13,$1}
    END{if(length(first)+length(second))exit 2}
' original.decisions translated.decisions latest > rows
cut -f1-12 rows | gzip -n -9 > outcomes.tsv.gz
cut -f1,2,13 rows | gzip -n -9 > builds-by-law.tsv.gz
gzip -n -9 -c history > history.tsv.gz
awk -F '\t' '$7=="review"{print $1 FS $2}' rows > selection.tsv
awk -F '\t' '{a[$7]++} END{for(i in a) print i FS a[i]}' rows | sort > counts.tsv
sha256sum < library.ir > library.sha256
cmp library.ir "$here/library.ir"
sha256sum builds.tsv builds-by-law.tsv.gz history.tsv.gz input.sha256 library.sha256 outcomes.tsv.gz counts.tsv selection.tsv > report.sha256
cat counts.tsv
