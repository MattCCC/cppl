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
bash "$math/batches/check.sh" .
sort -cu "$here/recovered.tsv"
gzip -dc "$db/outcomes.tsv.gz" | awk -F '\t' '
    NF!=12 || seen[$1,$2]++ || source[$1,$3]++ {exit 2}
    $7=="review" {
        if($8!="review" || $10!="review" || length($12)!=64 || length($6)!=64)exit 2
        print $3 FS $2 FS $1 FS $6
    }' | sort | cmp - "$here/recovered.tsv"
cut -f2,3 "$here/recovered.tsv" | awk -F '\t' '{print $2 FS $1}' | sort | cmp - "$db/selection.tsv"
for release in recovered accepted; do
    manifest="$here/$release.tsv"
    sort -cu "$manifest"
    awk -F '\t' 'NR==FNR{
        if(NF!=4 || $1 in want || $3!~/^(stdlib|mathcomp|lean)$/ || length($4)!=64 || $4~/[^0-9a-f]/)exit 2
        want[$1]=$3=="lean"?"lean":"rocq";next
    }
        $3 in want{if($2!=want[$3])exit 2;print;delete want[$3]}
        END{if(length(want))exit 2}' "$manifest" "$math/library.ir" > "$release.ir"
    cat "$release.ir" "$manifest" | sha256sum | cmp - "$here/$release.sha256"
    for view in original translated; do
        awk -F '\t' 'NR==FNR{if($2 in want)exit 2;want[$2];next}
            $1 in want{print;delete want[$1]}
            END{if(length(want))exit 2}' "$manifest" "$view" | sort > "$view.$release"
    done
    cmp "original.$release" "translated.$release"
    sha256sum < "original.$release" | cmp - "$here/$release-text.sha256"
done
awk -F '\t' 'FILENAME!=ARGV[3]{if(added[$1]++)exit 2;next} !($3 in added)' \
    "$here/recovered.tsv" "$here/accepted.tsv" "$math/library.ir" |
    sha256sum | cmp - "$db/library.sha256"
cat recovered.ir accepted.ir > selections.ir
if [[ $# == 2 ]]; then
    (cd "$input" && sha256sum --quiet -c "$math/environments.sha256")
    # Bind each original row and the exact law text to its two independent
    # fingerprints. The offline path checks the aggregate digests above.
    awk -F '\t' 'BEGIN{OFS=FS}{print $3,$2,$1,"-","-"}' "$here/accepted.tsv" > accepted.origins
    awk -F '\t' 'FILENAME==ARGV[1]{src[$2]=$1;next}{print src[$1] FS $0}' \
        accepted.origins original.accepted > accepted.laws
    bash "$math/native.sh" batch-keys accepted.origins accepted.laws accepted.ir | sort > accepted.keys
    gzip -dc "$math/backlog/batches/keys.gz" | awk -F '\t' '
        FILENAME==ARGV[1]{want[$1,$2];next}
        ($1,$2) in want{print;delete want[$1,$2]}
        END{if(length(want))exit 2}' accepted.origins - | sort | cmp - accepted.keys
    # MathComp also imports Stdlib. Use the same single owner as discover.sh.
    awk -F '\t' '
        FILENAME==ARGV[1]{want[$2,$3]=$0;next}
        FILENAME==ARGV[3] && $3!~/^mathcomp\./{next}
        ($2,$3) in want{if(want[$2,$3]!=$0 || seen[$2,$3]++)exit 2}
        END{if(length(seen)!=length(want))exit 2}
    ' selections.ir "$input"/math-{rocq,boot,public,special,interval,boolean,lattice,nested,nested-bool,nested-set,logic,exposed,rewritten}.ir
fi
