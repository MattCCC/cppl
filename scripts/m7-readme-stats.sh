#!/usr/bin/env bash
# Print validated counts after ci-native-kernel without updating documentation.
set -euo pipefail
export LC_ALL=C
die() { echo "M7 statistics: $*" >&2; exit 1; }
(( $# == 0 )) || die "usage: bash scripts/m7-readme-stats.sh"

cd "$(dirname "$0")/.."
proofs=${CPPL_NATIVE_OBLIGATIONS_DIR:-build/formal-native-obligations}
semantics=${CPPL_NATIVE_SEMANTICS_DIR:-build/formal-native-semantics}
tree=$(bash tools/formal/native_tree.sh)
for report in "$proofs/obligations-passed" "$semantics/semantics-passed"; do
    [[ -s $report && $(tail -n 1 "$report") == "tree"$'\t'"$tree" ]] ||
        die "missing or stale $report"
done
[[ -s $semantics/host-tree && $(<"$semantics/host-tree") == "$tree" ]] ||
    die "missing or stale host comparison"

header=$(head -n 1 "$proofs/obligations-passed")
pattern='^Native obligations: ([0-9]+) proven at their statements, 0 unresolved; ([0-9]+) audited theorems, ([0-9]+) definitions of the specification$'
[[ $header =~ $pattern ]] || die "unexpected report or unresolved obligations"
passed=${BASH_REMATCH[1]}
theorems=${BASH_REMATCH[2]}
definitions=${BASH_REMATCH[3]}
[[ $(wc -l < "$proofs/audited") -eq $theorems && $(wc -l < "$proofs/specified") -eq $definitions ]] ||
    die "report and manifest counts differ"
[[ $(awk -F '\t' '!/^#/ && NF {n++} END {print n}' tools/formal/audit/obligations.tsv) -eq $passed ]] ||
    die "registered obligation count differs"
[[ $(head -n 1 "$semantics/host-passed") =~ ^Native\ semantics:\ ([0-9]+)\ states\ agree ]] ||
    die "unexpected host comparison"
native=${BASH_REMATCH[1]}
[[ $(head -n 1 "$semantics/semantics-passed") =~ ^Rocq\ semantics:\ ([0-9]+)\ states\ and\ ([0-9]+)\ rule\ verdicts ]] ||
    die "unexpected Rocq comparison"
formal=${BASH_REMATCH[1]}
verdicts=${BASH_REMATCH[2]}

grouped() {
    local n=$1 suffix=''
    while (( ${#n} > 3 )); do
        suffix=",${n: -3}$suffix"
        n=${n%???}
    done
    printf '%s%s' "$n" "$suffix"
}

[[ $(bash tools/formal/native_tree.sh) == "$tree" ]] || die "native sources changed during validation"
echo "$(grouped "$theorems") theorems, $passed registered obligations, $(grouped "$definitions") specification definitions"
echo "$(grouped "$native") native states, $(grouped "$formal") Rocq states, $(grouped "$verdicts") rule verdicts"
