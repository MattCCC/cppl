#!/usr/bin/env bash
# Validates the semantics the native refinement reads the kernel's C++ with
# (NATIVE_VALIDATION.md): the ISO-derived reference of
# tests/formal/semantics/reference, the host compiler and the interpreter of
# NativeCxxSemantics.v have to agree on every enumerated state, and every
# form of C++ the kernel is written in has to be validated or recorded.
#
#   tools/formal/verify_native_semantics.sh [host|formal|all]
#
# host runs the reference and the compiler only and needs no Rocq. Evidence
# about a semantics, not a proof of the kernel.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"
mode=${1:-all}
case $mode:$# in host:[01] | formal:[01] | all:[01]) ;; *)
    echo "usage: $0 [host|formal|all]" >&2; exit 2 ;;
esac
out=${CPPL_NATIVE_SEMANTICS_DIR:-"$root/build/formal-native-semantics"}
mkdir -p "$out"
out=$(cd "$out" && pwd)
mkdir "$out/.semantics-lock" 2>/dev/null || { echo "native semantics gate already running: $out/.semantics-lock" >&2; exit 1; }
trap 'rmdir "$out/.semantics-lock"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
rm -f "$out/host-passed" "$out/host-tree" "$out/semantics-passed"
tree=$(bash "$root/tools/formal/native_tree.sh")
# Evidence is for the tree the whole run read.
same_tree() {
    [[ $(bash "$root/tools/formal/native_tree.sh") == "$tree" ]] || { echo 'the tree changed during the run' >&2; exit 1; }
}
source "$root/tools/formal/native_semantics_lib.sh"

# The rows of the formal side carry the compiler's outcomes, so it always runs.
native_inventory "$root"
bash tests/formal/native_semantics_jobs.sh
bash tests/formal/native_defined.sh
semantic_references "$out"
semantic_probes "$out"
for suite in "${semantic_suites[@]}"; do
    semantic_driver "$out" "$root" "$semantics" "$suite"
    semantic_trace "$out" "$suite"
    semantic_compare "$out" "$suite"
    semantic_driver "$out" "$root" "$semantics" "$suite" plain
    semantic_defined "$out" "$suite"
    cat "$out/$suite.defined-report"
done
states=$(awk '{split($3, s, "="); n += s[2]} END {print n}' "$out"/*.native-report)
echo "Native semantics: $states states agree with the reference (seed $semantic_seed, $semantic_samples samples); $out/*.native-report" |
    tee "$out/host-passed"
same_tree
echo "$tree" > "$out/host-tree"
if [[ $mode == host ]]; then exit 0; fi

source "$root/tools/formal/rocq-env.sh"
model="$out/model"
sh "$root/tools/formal/check.sh" "$model" --module NativeKernelEncoding
cp "$semantics"/rocq/*.v "$root"/tools/formal/audit/FactRows.v "$model"
modules=(FactRows SemanticComparison SemanticCoverage SemanticVerdicts SemanticFacts SemanticOrders SemanticAccounting)
rows=()
for suite in "${semantic_suites[@]}"; do
    semantic_program "$out" "$root" "$semantics" "$suite" "$model"
    modules+=("$(semantic_title "$suite")ProbeText" "$(semantic_title "$suite")ProbeProgram")
    semantic_rows "$out" "$suite" "$model" > "$out/$suite.modules"
    mapfile -t -O "${#rows[@]}" rows < "$out/$suite.modules"
done
awk -f "$root/tools/formal/audit/check_rows.awk" -v size=16 -v out="$model" "$semantics/verdict_defects.tsv" \
    "$model/CheckEdges.v" > "$out/verdicts.modules"
mapfile -t -O "${#rows[@]}" rows < "$out/verdicts.modules"
awk -f "$semantics/rocq/accounting.awk" "$semantics/primitives.tsv" "$semantics/residual.tsv" > "$model/SemanticAccounting.v"
# One target that needs every file of rows, so that nothing else is built.
{
    echo '(* Generated: every file of semantic rows. *)'
    printf 'From CppL Require %s.\n' SemanticAccounting SemanticFacts SemanticOrders "${rows[@]}"
} > "$model/SemanticValidation.v"
modules+=("${rows[@]}" SemanticValidation)
if ! CPPL_COQ_KEEP_GOING=1 semantic_prove "$model" module_SemanticValidation "${modules[@]}" > "$out/rocq.log" 2>&1; then
    tail -n 20 "$out/rocq.log" >&2
    awk -F '\t' '$2 == "failed" {print $3}' "$model/coq-timing.tsv" > "$out/failed.modules"
    while IFS= read -r module; do
        echo "--- $module" >&2
        semantic_diagnose "$model" "$module" > "$out/$module.diagnosis" || true
        awk '!/\(0%nat, \[\]\)/ && n++ < 20 {print substr($0, 1, 400)}' "$out/$module.diagnosis" >&2
    done < "$out/failed.modules"
    semantic_error "the Rocq semantics and the reference disagree; $out/*.diagnosis"
    exit 1
fi
audited=0
formal=0
verdicts=0
for module in "${rows[@]}" SemanticAccounting SemanticFacts SemanticOrders SemanticComparison; do
    expected=$(grep -c '^Print Assumptions ' "$model/$module.v" || true)
    closed=$(grep -c '^Closed under the global context$' "$model/$module.out" || true)
    [[ $expected == "$closed" ]] || { semantic_error "$module rests on an assumption: $model/$module.out"; exit 1; }
    audited=$((audited + closed))
    formal=$((formal + $(grep -c '^  Row ' "$model/$module.v" || true)))
    verdicts=$((verdicts + $(grep -c '^Theorem holds_check_' "$model/$module.v" || true)))
done
{
    echo "Rocq semantics: $formal states and $verdicts rule verdicts agree; $audited theorems closed"
    for suite in "${semantic_suites[@]}"; do cat "$out/$suite.defined-report"; done
    awk -F '\t' '!/^#/ {n[$6]++} END {for (k in n) print "accounting\t" k "\t" n[k]}' "$semantics/primitives.tsv" | sort
    awk -F '\t' '!/^#/ && $6 != "exact" {print $6 "\t" $2 "\t" $4}' "$semantics/primitives.tsv" | sort
    awk -F "\t" '!/^#/ {print "defect\trule verdict " $1 "\t" $2}' "$semantics/verdict_defects.tsv"
    awk -F '\t' '!/^#/ && NF {print "not validated\t" $1 "\t" $2}' "$semantics/residual.tsv"
} > "$out/semantics-report"
same_tree
{ cat "$out/semantics-report"; printf 'tree\t%s\n' "$tree"; } > "$out/semantics-passed"
cat "$out/semantics-report"
