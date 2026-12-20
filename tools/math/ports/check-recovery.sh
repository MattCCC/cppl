#!/usr/bin/env bash
# Verify provenance, scope and both public views. This never accepts proofs.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
math=$(dirname "$here")
db=$math/backlog/recovery
[[ $# == 1 || $# == 2 ]] || { echo 'check-recovery.sh RENDERED [PINNED_INPUT]' >&2; exit 2; }
if [[ $# == 2 ]]; then input=$(realpath -e "$2"); fi
cd "$1"
bash "$math/backlog/check-recovery.sh" "$db"
sort -cu "$here/recovered.tsv"
gzip -dc "$db/outcomes.tsv.gz" | awk -F '\t' '
    NF!=12 || seen[$1,$2]++ || source[$1,$3]++ {exit 2}
    $7=="review" {
        if($8!="review" || $10!="review" || length($12)!=64 || length($6)!=64)exit 2
        print $3 FS $2 FS $1 FS $6
    }' | sort | cmp - "$here/recovered.tsv"
cut -f2,3 "$here/recovered.tsv" | awk -F '\t' '{print $2 FS $1}' | sort | cmp - "$db/selection.tsv"
manifest="$here/recovered.tsv"
awk -F '\t' 'NR==FNR{if($1 in want)exit 2;want[$1]=$3=="lean"?"lean":"rocq";next}
    $3 in want{if($2!=want[$3])exit 2;print;delete want[$3]}
    END{if(length(want))exit 2}' "$manifest" "$math/library.ir" > recovered.ir
cat recovered.ir "$manifest" | sha256sum | cmp - "$here/recovered.sha256"
awk -F '\t' 'NR==FNR{added[$1];next} !($3 in added)' "$manifest" "$math/library.ir" |
    sha256sum | cmp - "$db/library.sha256"
for view in original translated; do
    awk -F '\t' 'NR==FNR{if($2 in want)exit 2;want[$2];next}
        $1 in want{print;delete want[$1]}
        END{if(length(want))exit 2}' "$manifest" "$view" | sort > "$view.recovered"
done
cmp original.recovered translated.recovered
sha256sum < original.recovered | cmp - "$here/recovered-text.sha256"
if [[ $# == 2 ]]; then
    (cd "$input" && sha256sum --quiet -c "$math/environments.sha256")
    # MathComp also imports Stdlib. Use the same single owner as discover.sh.
    awk -F '\t' '
        FILENAME==ARGV[1]{want[$2,$3]=$0;next}
        FILENAME==ARGV[3] && $3!~/^mathcomp\./{next}
        ($2,$3) in want{if(want[$2,$3]!=$0 || seen[$2,$3]++)exit 2}
        END{if(length(seen)!=length(want))exit 2}
    ' recovered.ir "$input"/math-{rocq,boot,public,special,interval,boolean,lattice,nested,nested-bool,nested-set,logic,exposed,rewritten}.ir
fi
