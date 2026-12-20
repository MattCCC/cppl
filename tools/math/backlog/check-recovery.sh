#!/usr/bin/env bash
# Check the archived scheduling ledger independently of the compiler.
set -euo pipefail
export LC_ALL=C
db=$(cd "$(dirname "$0")" && pwd)
cd "${1:-$db/recovery}"
sha256sum --quiet -c report.sha256
for f in history.tsv.gz outcomes.tsv.gz builds-by-law.tsv.gz; do gzip -t "$f"; done
awk -F '\t' '
    function badhash(s) {return length(s)!=64 || s~/[^0-9a-f]/}
    function failed(s) {return s~/^(kernel-rejection|resource-limit|cpp-semantic|unsupported-semantics)$/}
    FILENAME==ARGV[1] {
        if(NF!=3 || $1!=int((FNR+1)/2) || $2!=(FNR%2?"cppl":"cppl-recheck") || badhash($3))exit 2
        if($2=="cppl-recheck")build[$1]
        next
    }
    FILENAME==ARGV[2] {
        if($1=="proof"){
            if(($3,$4) in origin)exit 2
            origin[$3,$4]=$2 FS $5
        }
        next
    }
    FILENAME==ARGV[3] {
        k=$2 SUBSEP $3
        id=$2 SUBSEP $4
        if(NF!=13 || !($1 in build) || !(id in origin) || origin[id]!=$6 FS $5 ||
           seen[$1,k]++ || badhash($7) || done[k] || $1<=last[k])exit 2
        if($1==1){
            if(id in used)exit 2
            used[id];base[k]=$4 FS $5 FS $6 FS $7
        }
        if(!(k in base) || base[k]!=$4 FS $5 FS $6 FS $7)exit 2
        if($13=="-"){
            if(!failed($8) || $9!="-" || $10!="-" || $11!="-" || $12!="-")exit 2
            reason[k]=$8
        } else {
            if(badhash($13) || failed($8) || $9=="-" || $11=="-")exit 2
            done[k]=1
        }
        proof[k]=$13;last[k]=$1;next
    }
    FILENAME==ARGV[4] {
        k=$1 SUBSEP $2
        if(NF!=3 || !(k in last) || last[k]!=$3 || built[k]++)exit 2
        next
    }
    {
        k=$1 SUBSEP $2
        if(NF!=12 || !(k in base) || !built[k] || base[k]!=$3 FS $4 FS $5 FS $6 ||
           $12!=proof[k] || (!done[k] && (last[k]==1 || $7!=reason[k])) ||
           (done[k] && ($7!=($8=="review"?$10:$8) || failed($7))))exit 2
        delete base[k];count[$7]++
    }
    END{
        if(!length(origin) || length(used)!=length(origin) || length(base))exit 2
        for(i in count)print i FS count[i]
    }
' builds.tsv <(gzip -dc "$db/records.tsv.gz") <(gzip -dc history.tsv.gz) \
    <(gzip -dc builds-by-law.tsv.gz) <(gzip -dc outcomes.tsv.gz) | sort | cmp - counts.tsv
gzip -dc outcomes.tsv.gz | awk -F '\t' '$7=="review"{print $1 FS $2}' | cmp - selection.tsv
