#!/usr/bin/env bash
set -euo pipefail

checker=$1
cd "$2"
work=$3
table=docs/agent/GRAMMAR_COVERAGE.tsv
"$checker" grammar

# The grammar enumerates the syntax. Separately require regression
# citations for the normative rules in SPEC sections 5 through 24.
registry=tests/CMakeLists.txt
coverage=tests/architecture/core_regressions.awk
awk -f "$coverage" docs/SPEC.md "$registry"
missing=$(printf 'UNCITED-%03d' 1)
awk -v id="$missing" '{print} /^# 5\. / {print "[" id "] A new obligation."}' docs/SPEC.md > "$work/extended.md"
if awk -f "$coverage" "$work/extended.md" "$registry" > "$work/extensions.log" 2>&1; then
    echo 'a new rule without regression evidence escaped the core audit' >&2
    exit 1
fi
grep -Fq "no registered regression cites core rule $missing" "$work/extensions.log"
# The scripts remain on disk. A missing registration must still fail.
if awk -f "$coverage" docs/SPEC.md /dev/null > "$work/unregistered.log" 2>&1; then
    echo 'the core audit accepted an empty test registry' >&2
    exit 1
fi
grep -Fq 'no registered regression cites core rule' "$work/unregistered.log"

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
reject_table 'scope or EBNF changed' 'NR == 2 {$13 = $13 " | other"} {print}'
reject_table 'scope or EBNF changed' '$1 == "resource-contract" {$2 = "core"} {print}'
reject_table 'missing production' '$1 != "binder"'
reject_table 'missing production' '$1 != "concrete-product"'
reject_table 'scope or EBNF changed' '$1 == "implication" {sub(/implication \]/,"disjunction ]",$13)} {print}'
reject_table 'scope or EBNF changed' '$1 == "concrete-atom" {$2 = "schema"} {print}'
reject_table 'invalid stage anchor' '$1 == "type-arg" {$7 = "vir/include/cppl/vir/module.hpp#Law"} {print}'
reject_table 'invalid stage anchor' '$1 == "concrete-law" {$9 = "compiler/driver/src/math_mode.cpp#lower_general"} {print}'
reject_table 'unregistered regression' '$1 == "type" {$10 = "typed_law"} {print}'
reject_table 'invalid stage anchor' 'NR == 2 {$4 = $5} {print}'
for stage in 4 5 6 7 8 9; do
    reject_table 'missing source identifier' -v column="$stage" 'NR == 2 {$column = $column "_no_such_symbol"} {print}'
done
reject_table 'unregistered regression' 'NR == 2 {$10 = "absent"} {print}'
reject_table 'unregistered regression' 'NR == 2 {$11 = "absent"} {print}'
# A regression outside e2e and negative is named by its registered test, also
# one add_test registers; a name no test has, or a path, is refused.
reject_table 'unregistered regression' '$1 == "implication" {$10 = $10 ",conformance_absent"} {print}'
reject_table 'unregistered regression' '$1 == "implication" {$10 = $10 ",conformance/grammar_productions"} {print}'
reject_table 'duplicate regression' '$1 == "implication" {$11 = $11 ",negative_math_schemas"} {print}'
reject_table 'regression cites no mapped rule' '$1 == "implication" {$10 = $10 ",conformance_spec_examples"} {print}'
reject_table 'regression cites no mapped rule' '$1 == "implication" {$11 = $11 ",format_check"} {print}'
reject_table 'unregistered unit' 'NR == 2 {$12 = "unit_absent_test"} {print}'
# The suite and the rule each exist independently. Neither can stand
# in for a regression that actually cites the production's rule.
reject_table 'lacks a linked regression citing' '$1 == "proof-body" {$3 = "DEP-009"} {print}'
reject_table 'lacks a linked regression citing' '$1 == "loop-clauses" {$12 = "-"} {print}'
# Keep all genuine links. An extra unrelated or duplicate suite cannot
# earn credit from them, even though its target is registered.
reject_table 'duplicate regression' '$1 == "let-statement" {$10 = $10 "," $10} {print}'
reject_table 'regression cites no mapped rule' '$1 == "let-statement" {$10 = $10 ",valid_law"} {print}'
reject_table 'regression cites no mapped rule' '$1 == "let-statement" {$11 = $11 ",verified_loops"} {print}'
reject_table 'regression cites no mapped rule' '$1 == "let-statement" {$12 = "unit_trust_closure_test"} {print}'
