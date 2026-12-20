#!/usr/bin/env bash
# Exploratory translation only. Outputs cannot be selected as upstream IDs.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?frontier directory}"
sha256sum --quiet -c index.sha256
run=$(mktemp -d "$PWD/survey.XXXXXXXX")
echo "$run"
cd "$run"
touch trace.tsv
awk -v OFS='\t' -v trace=trace.tsv -v rejected=unsupported -f "$here/backlog/route.awk" \
    -f "$here/decode.awk" ../scalar.ir |
    awk -v manifest="$here/direct-truncation.txt" -f "$here/truncation.awk" > trees
awk -v rejected=refused -v exact="$here/exact-subtraction.txt" \
    -f "$here/translate.awk" trees > translations
awk -F '\t' 'BEGIN{OFS=FS}
    NR==FNR {if(NF!=5 || ($1 in src))exit 2;src[$1]=$2;next}
    !($1 in src) || NF!=2 {exit 2}
    {print "survey", $1, $2}' origins translations > proposals
touch aliases refused unsupported
awk -v queue=aliases -f "$here/header.awk" proposals > candidates
awk 'BEGIN{OFS="\t"}
    FILENAME==ARGV[1] {
        if(NF!=5 || $1 in where)exit 2
        where[$1]=$4 OFS $5
        next
    }
    FILENAME==ARGV[2] {
        if(NF!=5 || ($1 in live) || ($5 in full))exit 2
        live[$1]=1;full[$5]=$1
        src[$1]=$2=="lean"?"lean":($3~/^mathcomp\./?"mathcomp":"stdlib")
        name[$1]=$3
        next
    }
    {
        key=FILENAME==ARGV[3]?full[$2]:(FILENAME==ARGV[4]?$1:$2)
        if(!(key in live))exit 2
        stage=FILENAME==ARGV[3]?"decode":(FILENAME==ARGV[4]?"translate":(FILENAME==ARGV[5]?"alias":"candidate"))
        target="-"
        if(stage=="alias" && $3=="duplicate"){
            if(!($5 in name))exit 2
            target=src[$5] "/" name[$5]
        }
        reason=stage=="candidate"?"pending":(stage=="translate"?$2:$3)
        print stage,reason,src[key],name[key],key,target,(key in where?where[key]:"-\t-")
        delete live[key]
    }
    END{if(length(live))exit 2}' trace.tsv origins unsupported refused aliases candidates | sort > queue.tsv
awk -F '\t' '{n[$1]++} END{for(k in n)print k,n[k]}' queue.tsv | sort >&2
