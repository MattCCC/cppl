#!/usr/bin/env bash
# Mutation test of the semantics gate: every error of
# tests/formal/semantics/mutations.tsv, made in a copy of the kernel, of a
# probe or of the Rocq definition of C++, has to be found by the comparison
# that finds none without it.
#
#   tools/formal/test_native_semantics.sh [host|formal|all] [mutation...]
#
# verify_native_semantics.sh has to have passed: its reference, traces and
# compiled model are the unchanged side. A mutant that does not build is an
# error of this test, not a mutant found.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"
mode=${1:-all}
case $mode in host | formal | all) shift || true ;; *)
    echo "usage: $0 [host|formal|all] [mutation...]" >&2; exit 2 ;;
esac
chosen=" $* "
out=${CPPL_NATIVE_SEMANTICS_DIR:-"$root/build/formal-native-semantics"}
source "$root/tools/formal/native_semantics_lib.sh"
evidence=$(sed -n 's/^tree\t//p' "$out/semantics-passed" 2>/dev/null || true)
if [[ $mode == host ]]; then evidence=$(cat "$out/host-tree" 2>/dev/null || true); fi
if [[ $evidence != "$(bash "$root/tools/formal/native_tree.sh")" ]]; then
    echo "verify_native_semantics.sh has not passed on this tree" >&2
    exit 1
fi
work="$out/mutants"
mkdir -p "$work"
jobs=${CPPL_SEMANTICS_MUTANTS:-4}
if [[ $mode != host ]]; then source "$root/tools/formal/rocq-env.sh"; fi

# The ledger and the reference of one probe, so that nothing else can be what
# a mutant is found by.
narrow() {
    local dir=$1 suite=$2 probe=$3
    mkdir -p "$dir"
    awk -F '\t' -v OFS='\t' -v suite="$suite" -v probe="$probe" '
        FNR == 1 { file++ }
        file == 1 {
            family = $2; starred = sub(/\*$/, "", family)
            if (!/^#/ && $1 == suite && ($2 == probe || starred && index(probe, family) == 1)) { $2 = probe; print > (dir "/ledger") }
            next
        }
        FNR == 1 || $2 == probe { print > (dir "/" suite ".reference") }
    ' dir="$dir" "$semantics/primitives.tsv" "$out/$suite.reference"
    [[ -s $dir/ledger && $(wc -l < "$dir/$suite.reference") -gt 1 ]]
}

# The outcomes and the detection of undefined behaviour stated for a whole
# family need not all show in one member of it, so they are not compared.
compare_probe() {
    local dir=$1 suite=$2 area
    area=$(cut -f3 "$dir/ledger")
    awk -f "$semantics/native/compare.awk" -v suite="$suite" -v trace="$dir/$suite.trace" -v areas="$area" \
        "$dir/ledger" "$dir/$suite.reference" > "$dir/native-report" 2> "$dir/mismatch"
}

# mutate ID FILE ANCHOR REPLACEMENT
mutate() {
    awk -f "$root/tools/formal/mutate.awk" -v anchor="$3" -v replacement="$4" "$2" > "$work/$1/mutated" || return 1
    if cmp -s "$2" "$work/$1/mutated"; then echo "$1 changes nothing" >&2; return 1; fi
    cat "$work/$1/mutated" > "$2"
}

# native_mutant ID FILE SUITE PROBE ANCHOR REPLACEMENT -> found | survived | broken
native_mutant() {
    local id=$1 file=$2 suite=$3 probe=$4 dir="$work/$1"
    narrow "$dir" "$suite" "$probe" || { echo broken; return; }
    mkdir -p "$dir/kernel" "$dir/semantics"
    cp -a "$root/kernel/src" "$root/kernel/include" "$dir/kernel"
    cp -a "$semantics/probes" "$semantics/kernel_probes" "$dir/semantics"
    cp -a "$out/arithmetic" "$dir"
    # The unchanged trace of the probe has to pass the comparison that is to
    # fail for the mutant.
    awk -F '\t' -v probe="$probe" 'FNR == 1 || $2 == probe' "$out/$suite.trace" > "$dir/$suite.trace"
    compare_probe "$dir" "$suite" || { echo "$id: the control disagrees" >&2; echo broken; return; }
    case $file in probes/* | kernel_probes/*) file="$dir/semantics/$file" ;; *) file="$dir/$file" ;; esac
    mutate "$id" "$file" "$5" "$6" || { echo broken; return; }
    if ! CPPL_SEMANTICS_JOBS=2 semantic_driver "$dir" "$dir" "$dir/semantics" "$suite" > "$dir/build.log" 2>&1; then echo broken; return; fi
    semantic_jobs=2 semantic_trace "$dir" "$suite" || { echo broken; return; }
    if compare_probe "$dir" "$suite"; then echo survived
    elif grep -qE "semantic mismatch: .*$probe" "$dir/mismatch"; then echo found
    else echo broken; fi
}

# formal_mutant ID MODULE SUITE PROBE ANCHOR REPLACEMENT -> the same
formal_mutant() {
    local id=$1 module=$2 suite=$3 probe=$4 dir="$work/$1" model="$work/$1/model" title rows
    narrow "$dir" "$suite" "$probe" || { echo broken; return; }
    awk -F '\t' -v probe="$probe" 'FNR == 1 || $2 == probe' "$out/$suite.trace" > "$dir/$suite.trace"
    title="$(semantic_title "$suite")Probe"
    mkdir -p "$model"
    cp -a --reflink=auto "$out/model/." "$model"
    mapfile -t rows < <(awk -f "$semantics/rocq/rows.awk" -v suite="$suite" -v trace="$dir/$suite.trace" \
        -v program="${title}Program" -v size=1500 -v out="$model" "$dir/ledger" "$dir/$suite.reference")
    ((${#rows[@]} == 1)) || rows=("${rows[@]:0:1}")
    mutate "$id" "$model/$module.v" "$5" "$6" || { echo broken; return; }
    local modules=(SemanticComparison "${title}Text" "${title}Program" "${rows[0]}")
    # The changed definition still has to build, and the parser and the
    # probes with it.
    if ! CPPL_COQ_CACHE_DIR='' semantic_jobs=2 semantic_prove "$model" "module_${title}Program" "${modules[@]}" > "$dir/build.log" 2>&1 ||
        ! CPPL_COQ_CACHE_DIR='' semantic_jobs=2 semantic_prove "$model" module_SemanticComparison "${modules[@]}" >> "$dir/build.log" 2>&1; then
        echo broken
        return
    fi
    if (cd "$model" && ulimit -v "${CPPL_SEMANTICS_MEMORY_KIB:-12582912}" && timeout 600 "$COQC" -q -Q . CppL "${rows[0]}.v") > "$dir/rows.log" 2>&1; then
        echo survived
    elif grep -q 'The term "eq_refl\|Unable to unify\|is expected to have type' "$dir/rows.log"; then echo found
    else echo broken; fi
}

declare -A started
names=()
run_all() {
    local id side file suite probe anchor replacement running=0
    while IFS=$'\t' read -r id side file suite probe anchor replacement; do
        case $id in '' | \#*) continue ;; esac
        [[ $chosen == '  ' || $chosen == *" $id "* ]] || continue
        case $mode:$side in all:* | host:native | formal:formal) ;; *:native | *:formal) continue ;;
            *) echo "no such side: $side" >&2; return 1 ;; esac
        [[ -z ${started[$id]:-} && -n $replacement ]] || { echo "malformed mutation: $id" >&2; return 1; }
        started[$id]=1
        names+=("$id")
        if ((running >= jobs)); then wait -n || true; running=$((running - 1)); fi
        mkdir -p "$work/$id"
        : > "$work/$id/verdict"
        "${side}_mutant" "$id" "$file" "$suite" "$probe" "$anchor" "$replacement" > "$work/$id/verdict" 2> "$work/$id/errors" < /dev/null &
        running=$((running + 1))
    done < "$semantics/mutations.tsv"
    wait
}
run_all
((${#names[@]} > 0)) || { echo 'no mutation ran' >&2; exit 1; }
failed=0
for id in "${names[@]}"; do
    verdict=$(tail -n 1 "$work/$id/verdict")
    printf '%-28s %s\n' "$id" "${verdict:-broken}"
    if [[ $verdict != found ]]; then
        failed=$((failed + 1))
        tail -n 5 "$work/$id/errors" "$work/$id/build.log" "$work/$id/rows.log" 2>/dev/null | cut -c1-300 >&2 || true
    fi
done
if ((failed > 0)); then echo "semantic mutations: $failed of ${#names[@]} not found" >&2; exit 1; fi
echo "semantic mutations: all ${#names[@]} found"
