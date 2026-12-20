#!/usr/bin/env bash
# Negative diagnostics only. A proof of false disqualifies the candidate.
# Failure to prove false does not establish that the premises are satisfiable.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
scratch=$(cd "${1:?scratch directory}" && pwd)
run=$(mktemp -d "$scratch/premises.XXXXXXXX")
echo "$run" >&2
if [[ ${2:-} == --published ]]; then
    bash "$here/render.sh" "$here/library.ir" "$run"
    awk '{split($0,b,/[ (]/);print "published\t" b[2] "\t" $0}' "$run/laws" > "$run/source"
else
    cp "${2:?review TSV or --published}" "$run/source"
fi
cd "$run"
touch aliases contradicted unknown
awk -F '\t' 'BEGIN{OFS=FS}
    NF!=3 || $3!~/^law math_[A-Za-z0-9_]+\(.*\) proves \(.*\);$/ || seen[$1,$2]++ {exit 2}
    $3~/ expects / {
        sub(/^law math_/,"law math_premise_probe_",$3)
        sub(/ proves .*/," proves (false);",$3)
        print
    }' source > probes
awk -v queue=aliases -f "$here/header.awk" probes > candidates
if [[ -s candidates ]]; then
    jobs=${CPPL_MATH_JOBS:-2}
    bin=$(realpath -e "${CPPL_MATH_BIN:-$here/../../build/dev/bin}")
    [[ $jobs =~ ^[1-8]$ ]] || exit 2
    if [[ $jobs == 1 || $(wc -l < candidates) -lt $jobs ]]; then
        bash "$here/../../tests/support/bounded.sh" bash "$here/reconstruct.sh" "$run" \
            "$bin/cppl" "$bin/cppl-recheck" > log
        evidence=$(head -1 log)
    else
        evidence=$(bash "$here/parallel.sh" "$run" "$jobs" "$bin")
    fi
    sort candidates | cmp - "$evidence/accounted"
    awk -F '\t' 'BEGIN{OFS=FS}
        FILENAME==ARGV[1]{state[$1,$2]="contradicted";next}
        FILENAME==ARGV[2]{state[$2,$3]="unknown";next}
        FILENAME==ARGV[3]{
            if(NF!=5 || $3!="duplicate" || !(($4,$5) in state))exit 2
            state[$1,$2]=state[$4,$5];next
        }
        !(($1,$2) in state){exit 2}
        {print $1,$2 > state[$1,$2];delete state[$1,$2]}
        END{if(length(state))exit 2}' "$evidence/review" "$evidence/rejected" aliases probes
fi
sort -o contradicted contradicted
sort -o unknown unknown
echo "$run"
if [[ $2 == --published && -s contradicted ]]; then
    echo "Contradictory published premises" >&2
    exit 1
fi
