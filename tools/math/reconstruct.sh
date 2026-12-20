#!/usr/bin/env bash
# Stage 3. Re-derive candidates from discovery IR. Never execute candidate text.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
input=$(cd "${1:?discovery directory}" && pwd)
cppl=${2:-$root/build/dev/bin/cppl}
recheck=${3:-$root/build/dev/bin/cppl-recheck}
cppl=$(cd "$(dirname "$cppl")" && pwd)/$(basename "$cppl")
recheck=$(cd "$(dirname "$recheck")" && pwd)/$(basename "$recheck")
run=$(mktemp -d "$input/replay.XXXXXXXX")
echo "$run"
cd "$run"
touch review rejected
# Only declarations in the same restricted syntax as the released library.
awk -v queue=duplicates -f "$here/header.awk" "$input/candidates" > checked
cmp checked "$input/candidates"
batch_size=${CPPL_MATH_BATCH_SIZE:-128}
[[ $batch_size =~ ^[1-9][0-9]{0,2}$ ]] && ((batch_size<=128)) || exit 2
limit=()
if [[ -n ${CPPL_MATH_SECONDS:-} ]]; then
    [[ $CPPL_MATH_SECONDS =~ ^[1-9][0-9]{0,3}$ ]] || exit 2
    limit=(timeout --kill-after=5 "$CPPL_MATH_SECONDS")
fi
split -d -a 8 -l "$batch_size" checked group-
replay_batch() {
    local batch=$1
    mkdir "$batch.work"
    (
        cd "$batch.work"
        cp "../$batch" pending
        attempt=0
        if [[ ${CPPL_MATH_TRACE:-0} == 1 ]]; then
            "$cppl" --cppl-version > version
            sha256sum "$cppl" "$recheck" > binaries.sha256
            printf '%q ' "${limit[@]}" "$cppl" -std=c++20 -ferror-limit=0 -fsyntax-only batch.cpp \
                --cppl-emit-evidence=batch.ev --cppl-trust-report > command
            printf '\n' >> command
        fi
        while [[ -s pending ]]; do
            cut -f3 pending > batch.cpp
            code=0
            "${limit[@]}" "$cppl" -std=c++20 -ferror-limit=0 -fsyntax-only batch.cpp \
                --cppl-emit-evidence=batch.ev --cppl-trust-report > report 2> diagnostics || code=$?
            if [[ ${CPPL_MATH_TRACE:-0} == 1 ]]; then
                attempt=$((attempt+1))
                mkdir "attempt-$attempt"
                cp pending batch.cpp diagnostics report command version binaries.sha256 "attempt-$attempt/"
                printf '%d\n' "$code" > "attempt-$attempt/status"
            fi
            if [[ $code == 124 && ${#limit[@]} != 0 ]]; then
                count=$(wc -l < pending)
                if ((count == 1)); then
                    awk '{print "resource-limit\t" $0}' pending >> ../rejected
                else
                    # Preserve input order and retry every undiagnosed row.
                    # Never use partial evidence from an interrupted run.
                    if [[ ${CPPL_MATH_ISOLATE:-0} == 1 ]]; then
                        split -d -a 3 -l 1 pending "../$batch-"
                    else
                        split -d -a 1 -l "$(((count+1)/2))" pending "../$batch-"
                    fi
                fi
                : > pending
                break
            fi
            if [[ $code == 0 ]]; then
                count=$(wc -l < pending | tr -d ' ')
                grep -Eq "^Laws proven: +$count$" report
                grep -Eq '^Laws trusted: +0$' report
                if [[ ${CPPL_MATH_TRACE:-0} == 1 ]]; then
                    cp batch.ev "attempt-$attempt/"
                    printf '%q ' "$recheck" batch.ev > "attempt-$attempt/recheck-command"
                    "$recheck" batch.ev > replay 2>recheck.log || {
                        cp replay recheck.log "attempt-$attempt/"
                        exit 1
                    }
                    cp replay recheck.log "attempt-$attempt/"
                else
                    "$recheck" batch.ev > replay
                fi
                grep -Fq "cppl-recheck: $count proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $count obligations," replay
                awk -F"'" '/^PROVEN obligation .*: law proposition / {print $2}' replay | sort > proven
                awk -F'[ (]' '{print $2}' batch.cpp | sort | cmp - proven
                cat pending >> ../review
                break
            fi
            [[ $code == 1 ]] || exit "$code"
            cat diagnostics >> failures
            # A mixed batch can fail before the prover sees the remaining rows.
            # Remove only diagnosed lines and recompile every survivor.
            awk -F: '
                FILENAME==ARGV[1] {
                    if ($1=="batch.cpp" && /: error \[/) {
                        split($4,t,/[][]/); reason[$2]=t[2]
                    }
                    next
                }
                FNR in reason {print reason[FNR] "\t" $0 >> "../rejected"; removed++; next}
                {print}
                END {if(!removed) exit 2}' diagnostics pending > remaining
            mv remaining pending
        done
    )
    if [[ -f $batch-000 ]]; then
        local single
        for single in "$batch"-[0-9][0-9][0-9]; do
            replay_batch "$single"
        done
    elif [[ -f $batch-0 ]]; then
        replay_batch "$batch-0"
        replay_batch "$batch-1"
    fi
}
for batch in group-????????; do
    replay_batch "$batch"
done
{ cat review; cut -f2- rejected; } | sort > accounted
sort checked | cmp - accounted
wc -l review rejected
cut -f1 rejected | sort | uniq -c
