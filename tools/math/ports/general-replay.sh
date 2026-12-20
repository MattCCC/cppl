#!/usr/bin/env bash
# Replay unmodified mathematical declarations. Discovery only. A successful
# replay does not validate the mapping from the source theorem or publish it.
set -euo pipefail
export LC_ALL=C
[[ $# == 3 || $# == 4 ]] || { echo "general-replay.sh RUN BIN OUT [PREVIOUS|IDS]" >&2; exit 2; }
src=$(realpath -e "$1")
bin=$(realpath -e "$2")
(cd "$src" && sha256sum --quiet -c snapshot.sha256)
mkdir "$3"
out=$(realpath -e "$3")
touch "$out/previous"
if [[ $# == 4 ]]; then
    # A stopped job may have finished only some batches. Use just the
    # rows already attempted, never an incomplete job's entire input.
    if [[ -f $4 ]]; then
        test -s "$4"
        cp "$4" "$out/ids"
    elif [[ -f $4/snapshot.sha256 ]]; then
        # Another process can already be checking a disjoint snapshot.
        # Its matching rows remain explicitly skipped in this result.
        (cd "$4" && sha256sum --quiet -c snapshot.sha256)
        awk -F '\t' 'BEGIN{OFS=FS}
            FILENAME==ARGV[1]{if($2=="native-syntax")known[$1]; next}
            $1 in known{split($2,a,/[ (]/);print $1,a[2],$2}
        ' "$4/index.tsv" "$4/laws.tsv" > "$out/previous"
    elif [[ -f $4/completed.sha256 ]]; then
        (cd "$4" && sha256sum --quiet -c completed.sha256)
        cp "$4/all" "$out/previous"
    else
        cat "$4/replayed" > "$out/previous"
        cut -f2- "$4/rejected" >> "$out/previous"
    fi
fi
cd "$out"
sha256sum "$bin/cppl" "$bin/cppl-recheck" > binaries.sha256
"$bin/cppl" --cppl-version > version
cp "$src/snapshot.sha256" inputs.sha256
awk -F '\t' 'BEGIN{OFS=FS}
    FILENAME==ARGV[1] {
        if(NF!=4 || $3!~/^c:/)exit 2
        if(last!=$1){delete here;last=$1}
        sub(/@\[.*$/, "", $3)
        if(!here[$3]++)deps[$1]++
        next
    }
    FILENAME==ARGV[2] {
        if(NF!=7 || seen[$1]++)exit 2
        if($2=="native-syntax" || $2=="requires-model"){
            if(deps[$1]+0!=$3 || ($2=="native-syntax")!=($3==0))exit 2
            stage[$1]=$2
            delete deps[$1]
        }
        next
    }
    {
        if(NF!=2 || !($1 in stage) || $2!~/^law math_Lean(Esc)?_[[:alnum:]_]+\(/ ||
           $2!~/\);$/ || $2~/;.|[[:cntrl:]#]/ || split($2,a,/[ (]/)<3 || names[a[2]]++)exit 2
        if(stage[$1]=="native-syntax")print $1,a[2],$2
        else print $1,"requires-model" > "models.tsv"
        delete stage[$1]
    }
    END{if(length(stage) || length(deps))exit 2}
' "$src/references.tsv" "$src/index.tsv" "$src/laws.tsv" > all
# Delta mode schedules only changed text. No prior proof status is inherited.
if [[ -f ids ]]; then
    awk -F '\t' '
        FILENAME==ARGV[1]{if(NF!=1 || !length($1) || ($1 in want))exit 2;want[$1];next}
        $1 in want{print;delete want[$1];next}
        {print > "skipped"}
        END{if(length(want))exit 2}' ids all > queue
else
    awk 'FILENAME==ARGV[1]{old[$0];next} $0 in old{print > "skipped";next} {print}' previous all > queue
fi
touch skipped models.tsv replayed rejected
size=${CPPL_MATH_BATCH_SIZE:-32}
seconds=${CPPL_MATH_SECONDS:-3}
[[ $size =~ ^[1-9][0-9]{0,2}$ && $size -le 128 && $seconds =~ ^([1-9][0-9]{0,3}|0\.[1-9][0-9]?)$ ]]
split -d -a 6 -l "$size" queue part-
shopt -s nullglob
batch() {
    local file=$1
    mkdir "$file.work"
    (
        cd "$file.work"
        cp "../$file" pending
        i=0
        while [[ -s pending ]]; do
            i=$((i+1))
            cut -f3 pending > batch.cpp
            n=$(wc -l < pending)
            rc=0
            timeout --kill-after=5 "$seconds" "$bin/cppl" -std=c++20 -ferror-limit=0 -fsyntax-only batch.cpp \
                --cppl-emit-evidence=batch.ev --cppl-trust-report > report 2> "diagnostics.$i" || rc=$?
            if [[ $rc == 0 ]]; then
                grep -Eq "^Laws proven: +$n$" report
                grep -Eq '^Laws trusted: +0$' report
                "$bin/cppl-recheck" batch.ev > replay
                grep -q "^cppl-recheck: $n proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $n obligations," replay
                awk -F"'" '/^PROVEN obligation .*: law proposition / {print $2}' replay | sort > names
                cut -f2 pending | sort | cmp - names
                cat pending >> ../replayed
                break
            fi
            if [[ $rc == 124 ]]; then
                if ((n==1)); then
                    awk '{print "resource-limit\t" $0}' pending >> ../rejected
                else
                    # Do not keep rescheduling a slow model in overlapping
                    # halves. Bound the total cost to one retry per row.
                    split -d -a 3 -l 1 pending "../$file-"
                fi
                break
            fi
            [[ $rc == 1 ]] || exit "$rc"
            awk -F: '
                FILENAME==ARGV[1] {
                    if ($1=="batch.cpp" && /: error \[/) {
                        split($4,t,/[][]/); reason[$2]=t[2]
                    }
                    next
                }
                FNR in reason {print reason[FNR] "\t" $0 >> "../rejected"; removed++; next}
                {print}
                END{if(!removed)exit 2}' "diagnostics.$i" pending > remaining
            mv remaining pending
        done
    )
    local next
    for next in "$file"-???; do batch "$next"; done
}
for part in part-??????; do batch "$part"; done
{ cat replayed skipped; cut -f2- rejected; } | sort > accounted
sort all | cmp - accounted
sha256sum --quiet -c binaries.sha256
(cd "$src" && sha256sum --quiet -c snapshot.sha256)
cmp inputs.sha256 "$src/snapshot.sha256"
sha256sum inputs.sha256 all previous queue skipped models.tsv replayed rejected binaries.sha256 > completed.sha256
wc -l all queue skipped replayed rejected models.tsv
cut -f1 rejected | sort | uniq -c
