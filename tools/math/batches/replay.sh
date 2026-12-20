#!/usr/bin/env bash
# Run only the prepared targets. Both the driver and the independent
# checker must be from the same immutable directory throughout.
set -euo pipefail
export LC_ALL=C
[[ $# == 2 ]] || { echo 'replay.sh PLAN BIN' >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
math=$(dirname "$here")
bin=$(realpath -e "$2")
cd "$1"
sha256sum --quiet -c schedule.sha256
[[ ! -e checked-bin.sha256 ]]
(cd "$bin" && sha256sum cppl cppl-recheck) > checked-bin.sha256
jobs=${CPPL_MATH_JOBS:-2}
[[ $jobs =~ ^[1-8]$ ]] || exit 2
export CPPL_MATH_SECONDS=${CPPL_MATH_SECONDS:-5} CPPL_MATH_ISOLATE=1
export CPPL_MATH_BATCH_SIZE=${CPPL_MATH_BATCH_SIZE:-20}
replay() {
    local group=$1 run
    if [[ ! -s $group/candidates ]]; then
        mkdir "$group/empty"
        touch "$group/empty"/{review,rejected,accounted}
        realpath "$group/empty" > "$group/path"
    elif ((jobs>1 && $(wc -l < "$group/candidates")>=jobs)); then
        bash "$math/parallel.sh" "$group" "$jobs" "$bin" > "$group/path"
    else
        bash "$math/../../tests/support/bounded.sh" bash "$math/reconstruct.sh" "$group" \
            "$bin/cppl" "$bin/cppl-recheck" > "$group/log"
        head -1 "$group/log" > "$group/path"
    fi
    run=$(cat "$group/path")
    sort "$group/candidates" | cmp - "$run/accounted"
    { cat "$run/review"; cut -f2- "$run/rejected"; } | sort | cmp - "$run/accounted"
}
replay fresh-run
replay witness-run
mkdir slow
awk -F '\t' '$1=="resource-limit"' "$(cat fresh-run/path)/rejected" | cut -f2- > slow/candidates
# Each fresh timeout gets exactly one larger, isolated attempt.
CPPL_MATH_SECONDS=${CPPL_MATH_RETRY_SECONDS:-25} CPPL_MATH_BATCH_SIZE=1 replay slow
sha256sum --quiet -c schedule.sha256
(cd "$bin" && sha256sum cppl cppl-recheck) | cmp - checked-bin.sha256
wc -l "$(cat fresh-run/path)/review" "$(cat witness-run/path)/review" "$(cat slow/path)/review"
