#!/usr/bin/env bash
# Checked target attempts for the historical proof queue. No publication.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
usage() {
    echo 'proof-retry.sh run INPUT BIN OUT [PRIOR.tsv.gz REASON [PARTITION]]' >&2
    echo 'proof-retry.sh collect INPUT BIN OUT REPLAY [REPLAY ...]' >&2
    echo 'proof-retry.sh subset INPUT BIN OUT REPLAY' >&2
    exit 2
}
(( $# >= 4 )) || usage
action=$1
input=$(realpath -e "$2")
bin=$(realpath -e "$3")
mkdir "$4"
out=$(realpath -e "$4")
shift 4
[[ -x $bin/cppl && -x $bin/cppl-recheck ]]
(cd "$input" && sha256sum --quiet -c input.sha256)
(cd "$bin" && sha256sum cppl cppl-recheck) > "$out/toolchain"
cp "$input/input.sha256" "$out/"
if [[ $action == run ]]; then
    if [[ $# == 0 ]]; then
        cp "$input/candidates" "$out/"
    elif [[ $# == 2 || $# == 3 ]]; then
        # The prior ledger only schedules work. A different statement,
        # missing key or changed mapping invalidates the selection.
        gzip -dc "$1" | awk -F '\t' -v reason="$2" -v part="${3:-}" '
            NF!=12 || seen[$1,$2]++ {exit 2}
            $7==reason && (!part || $4==part){print $1 FS $2 FS $3 FS $4 FS $6}
        ' > "$out/selection"
        test -s "$out/selection"
        awk -F '\t' 'NR==FNR{want[$1,$2];next}
            ($1,$2) in want {print;delete want[$1,$2]}
            END{if(length(want))exit 2}' "$out/selection" "$input/candidates" > "$out/candidates"
    else
        usage
    fi
    jobs=${CPPL_MATH_JOBS:-2}
    [[ $jobs =~ ^[1-8]$ ]] || usage
    export CPPL_MATH_ISOLATE=1
    export CPPL_MATH_SECONDS=${CPPL_MATH_SECONDS:-5}
    if (( jobs > 1 && jobs <= $(wc -l < "$out/candidates") )); then
        run=$(bash "$here/parallel.sh" "$out" "$jobs" "$bin")
    else
        bash "$here/../../tests/support/bounded.sh" bash "$here/reconstruct.sh" "$out" \
            "$bin/cppl" "$bin/cppl-recheck" > "$out/replay.log"
        run=$(head -1 "$out/replay.log")
    fi
elif [[ ($action == collect && $# -gt 0) || ($action == subset && $# == 1) ]]; then
    if [[ $action == subset ]]; then
        sort -u "$1/checked" > "$out/candidates"
        test -s "$out/candidates"
    else
        cp "$input/candidates" "$out/"
    fi
    if [[ $# == 1 ]]; then
        run=$(realpath -e "$1")
    else
        run=$(bash "$here/combine.sh" "$out" "$@")
    fi
    # An external job must be checked again against the requested checker.
    for batch in "$run"/group-*.work; do
        [[ -s $batch/pending ]] || continue
        count=$(wc -l < "$batch/pending")
        "$bin/cppl-recheck" "$batch/batch.ev" > "$out/recheck"
        grep -Fq "cppl-recheck: $count proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $count obligations," "$out/recheck"
        awk -F"'" '/^PROVEN obligation .*: law proposition / {print $2}' "$out/recheck" | sort |
            cmp - <(awk -F'[ (]' '{print $2}' "$batch/batch.cpp" | sort)
    done
else
    usage
fi
printf '%s\n' "$run" > "$out/replay-path"
sort "$out/candidates" | cmp - "$run/accounted"
sort "$run/review" > "$out/review"
mkdir "$out/render"
bash "$here/render.sh" "$here/library.ir" "$out/render"
for view in original translated; do
    bash "$here/native.sh" shortlist "$out/render/$view" "$out/review" "$here/local.txt" \
        --decisions > "$out/$view.decisions"
done
bash "$here/native.sh" proof-ledger "$input" "$run" "$out" > "$out/rows"
if [[ -f $out/selection ]]; then
    cut -f1-4,6 "$out/rows" | cmp - <(sort "$out/selection")
fi
(cd "$bin" && sha256sum --quiet -c "$out/toolchain")
(cd "$input" && sha256sum --quiet -c "$out/input.sha256")
cd "$out"
test -s rows
gzip -n -9 -c rows > outcomes.tsv.gz
awk -F '\t' '{a[$7]++} END{for(i in a) print i FS a[i]}' rows | sort > counts.tsv
sha256sum toolchain input.sha256 outcomes.tsv.gz counts.tsv > results.sha256
cat counts.tsv
