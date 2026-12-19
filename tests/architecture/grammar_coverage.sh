#!/usr/bin/env bash
set -euo pipefail

checker=$1
cd "$2"
work=$3
table=docs/agent/GRAMMAR_COVERAGE.tsv
"$checker" grammar

reject_table() {
    local expected=$1
    shift
    awk -F '\t' -v OFS='\t' "$@" "$table" > "$work/changed.tsv"
    if "$checker" grammar "$work/changed.tsv" > "$work/log" 2>&1; then
        echo "accepted invalid grammar mapping ($expected)" >&2
        exit 1
    fi
    grep -F "$expected" "$work/log"
}

reject_table 'missing production' 'NR != 2'
reject_table 'duplicate or malformed' 'NR == 3 {print} {print}'
reject_table 'unknown rule' 'NR == 2 {$3 = "NO-SUCH-RULE"} {print}'
reject_table 'scope or EBNF changed' 'NR == 2 {$12 = $12 " | other"} {print}'
reject_table 'scope or EBNF changed' '$1 == "resource-contract" {$2 = "core"} {print}'
reject_table 'invalid stage anchor' 'NR == 2 {$4 = $5} {print}'
for stage in 4 5 6 7 8 9; do
    reject_table 'missing source identifier' -v column="$stage" 'NR == 2 {$column = $column "_no_such_symbol"} {print}'
done
reject_table 'unregistered regression' 'NR == 2 {$10 = "absent"} {print}'
reject_table 'unregistered regression' 'NR == 2 {$11 = "absent"} {print}'
