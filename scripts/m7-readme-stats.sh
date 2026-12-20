#!/usr/bin/env bash
# Check README.md and STATUS.md after ci-native-kernel. Pass --update to refresh
# the current summary from the same passing reports. Dated audit results
# and registry history stay intact. No proofs run here.
set -euo pipefail
export LC_ALL=C
die() { echo "M7 statistics: $*" >&2; exit 1; }
case "$#:$*" in 0:|1:--update) ;; *) die "usage: bash scripts/m7-readme-stats.sh [--update]" ;; esac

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
        n=${n:0:-3}
    done
    printf '%s%s' "$n" "$suffix"
}

# Match the entire line so that changed wording or a duplicate cannot
# silently leave a stale statistic in the README.
patterns=()
status_patterns=()
stale=0
check_line() {
    local path=$1 pattern=$2 line=$3
    [[ $(grep -Ec "$pattern" "$path") == 1 ]] || die "expected a unique match in $path for $line"
    if ! grep -Fxq -- "$line" "$path"; then
        echo "Expected $line"
        stale=1
    fi
}
statistic() {
    local count=$1 text=$2 pattern line number='[0-9,]+'
    if [[ $text == registered* ]]; then number='[0-9]+/[0-9]+'; fi
    # Quote the Markdown link as literal text in the extended regexp.
    pattern="^- _$number $(printf '%s\n' "$text" | sed 's/[]().[]/\\&/g')$"
    line="- _$count $text"
    check_line README.md "$pattern" "$line"
    patterns+=(-e "s|$pattern|$line|")
}
status_line() {
    check_line docs/STATUS.md "$1" "$2"
    status_patterns+=(-e "s@$1@$2@")
}
statistic "$(grouped "$theorems")" 'theorems_ in the last [full Rocq audit](docs/evidence/1.2.0.md#native-kernel-checks).'
statistic "$(grouped "$definitions")" 'formal specification definitions._'
statistic "$(grouped "$native")" 'native execution comparison states._'
statistic "$(grouped "$formal")" 'Rocq comparison states._'
statistic "$passed/$passed" 'registered native verification obligations passed._'
# The first successful update replaces the pending marker. Later runs
# replace only that summary. Reject duplicates, including both forms at once.
status_line '^(A new full audit is pending[.]|The native audit covers [0-9,]+ theorems, [0-9]+ of [0-9]+ registered obligations and [0-9,]+ specification definitions[.])$' \
    "The native audit covers $(grouped "$theorems") theorems, $passed of $passed registered obligations and $(grouped "$definitions") specification definitions."
status_line '^The host comparison covered [0-9,]+ states[.] The Rocq comparison covered [0-9,]+ states and [0-9,]+ rule verdicts[.]$' \
    "The host comparison covered $(grouped "$native") states. The Rocq comparison covered $(grouped "$formal") states and $(grouped "$verdicts") rule verdicts."
if (( stale )); then
    [[ ${1:-} == --update ]] || die "run with --update to refresh the public counts"
    [[ $(bash tools/formal/native_tree.sh) == "$tree" ]] || die "native sources changed during the update"
    inplace=(-i)
    if [[ $OSTYPE == darwin* ]] && ! sed --version >/dev/null 2>&1; then inplace=(-i ''); fi
    sed -E "${inplace[@]}" "${patterns[@]}" README.md
    sed -E "${inplace[@]}" "${status_patterns[@]}" docs/STATUS.md
    exec bash scripts/m7-readme-stats.sh
fi
echo "README.md and docs/STATUS.md match the native proof and comparison reports."
