#!/usr/bin/env bash
# Law coverage (`cppl check --cppl-coverage`, docs/DEVELOPER_GUIDE.md "Law
# coverage"): which claims reference, exercise and constrain each enumerator,
# field and verified function, as text or as the `cppl-coverage-1` document.
# It describes what was verified and changes nothing about it: the diagnostics
# and the exit status are those of `cppl check` alone.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/law-coverage.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    exit 1
}

# expect <status> <name> <arguments...>: runs cppl with the arguments, its
# output in <name>.out and <name>.err, and checks its exit status.
expect() {
    local wanted="$1" name="$2"
    shift 2
    local status=0
    "$CPPL" "$@" > "$name.out" 2> "$name.err" || status=$?
    [ "$status" = "$wanted" ] || {
        cat "$name.err" >&2
        fail "$name: exited $status, not $wanted"
    }
}

# same <name> <file>: the expected text of <name>'s output, exactly.
same() {
    if ! diff -u "$2" "$1.out" > "$1.diff"; then
        cat "$1.diff" >&2
        fail "$1: the output is not the one expected"
    fi
}

# Copied here so every location the report gives is relative and exact. The
# unit fails: `wrong`'s contract is false.
cp "$FIXTURES/law_coverage.cpp" .
cp "$FIXTURES/identity_law.cpp" .

# --- the report, as text --------------------------------------------------------
expect 1 text check --cppl-coverage -std=c++20 law_coverage.cpp
cat > text.expected <<'EOF'
law_coverage.cpp: 10 entries: 8 constrained, 0 exercised and not constrained, 1 referenced only, 1 not referenced
  enumerator Level::low
    constrained: law low_is_zero (named, law_coverage.cpp:32:26); law ranked (every-value, law_coverage.cpp:36:5)
    exercised: law ranked (arm, law_coverage.cpp:67:9); law below_high (arm, law_coverage.cpp:101:9); contract settle (arm, law_coverage.cpp:130:9)
    referenced: law low_is_zero (named, law_coverage.cpp:32:26)
  enumerator Level::mid
    constrained: law ranked (every-value, law_coverage.cpp:36:5)
    exercised: law ranked (arm, law_coverage.cpp:71:9); law below_high (arm, law_coverage.cpp:105:9); contract settle (arm, law_coverage.cpp:133:9)
    referenced: law mid_assumed [TRUSTED] (named, law_coverage.cpp:41:25); proof mid_in_a_step (named, law_coverage.cpp:53:29)
  enumerator Level::high = Level::top
    constrained: law ranked (every-value, law_coverage.cpp:36:5)
    exercised: law ranked (arm, law_coverage.cpp:75:9); law below_high (ruled-out, law_coverage.cpp:109:9); contract settle (ruled-out, law_coverage.cpp:136:9)
    referenced: contract wrong [UNRESOLVED] (named, law_coverage.cpp:148:26)
  enumerator Level::spare
    constrained: law ranked (every-value, law_coverage.cpp:36:5); law_instance spare_ranked (named, law_coverage.cpp:119:27)
    exercised: law ranked (arm, law_coverage.cpp:79:9); law below_high (ruled-out, law_coverage.cpp:111:9); contract settle (ruled-out, law_coverage.cpp:138:9)
    referenced: law_instance spare_ranked (named, law_coverage.cpp:119:27)
  field Range::lo: no claim names it
  field Range::hi
    constrained: law wide (named, law_coverage.cpp:59:27)
    referenced: law wide (named, law_coverage.cpp:59:27)
  function rank (exported)
    constrained: law low_is_zero (named, law_coverage.cpp:33:13); law ranked (named, law_coverage.cpp:37:13)
    referenced: law low_is_zero (named, law_coverage.cpp:33:13); law ranked (named, law_coverage.cpp:37:13); law mid_assumed [TRUSTED] (named, law_coverage.cpp:41:13); law all_low [UNRESOLVED] (named, law_coverage.cpp:46:13); proof mid_in_a_step (named, law_coverage.cpp:53:17); contract wrong [UNRESOLVED] (named, law_coverage.cpp:149:24)
  function width (exported)
    constrained: law wide (named, law_coverage.cpp:59:13)
    referenced: law wide (named, law_coverage.cpp:59:13)
  function settle (exported)
    constrained: contract settle (contract, law_coverage.cpp:125:19)
    referenced: contract settle (contract, law_coverage.cpp:125:19)
  function wrong (exported)
    referenced: contract wrong [UNRESOLVED] (contract, law_coverage.cpp:147:19)
EOF
same text text.expected

# The diagnostics and the exit status are those of `cppl check` alone.
expect 1 plain check -std=c++20 law_coverage.cpp
[ ! -s plain.out ] || fail "'cppl check' printed a report without '--cppl-coverage'"
cmp -s plain.err text.err || fail "'--cppl-coverage' changed what 'cppl check' diagnoses"
grep -q "error \[proof-failure\]: verified function 'wrong' does not satisfy its contract" text.err ||
    fail "'cppl check --cppl-coverage' did not report the false contract"
expect 0 verified check --cppl-coverage -std=c++20 identity_law.cpp
grep -qxF "identity_law.cpp: 1 entries: 1 constrained, 0 exercised and not constrained, 0 referenced only, 0 not referenced" \
    verified.out || fail "a verified unit's coverage was not reported"

# --- the report, as the cppl-coverage-1 document -------------------------------
expect 1 json check --cppl-coverage --cppl-json -std=c++20 law_coverage.cpp
cmp -s json.err text.err || fail "'--cppl-json' changed what 'cppl check --cppl-coverage' diagnoses"
head -n 2 json.out | tail -n 1 | grep -qxF '  "schema": "cppl-coverage-1",' || fail "the document names no schema"
for field in '"complete": true' '"kind": "law_instance"' '"subject": "spare_ranked"' '"status": "TRUSTED"' \
    '"status": "UNRESOLVED"' '"link": "every-value"' '"link": "ruled-out"' '"link": "contract"' \
    '"name": "Level::high"' '"Level::top"' '"name": "Range::lo"' '"exported": true' '"declaration": null'; do
    grep -qF "$field" json.out || fail "the coverage document does not state $field"
done
grep -q '"cppl-diagnostics-1"' json.out && fail "the coverage document is not printed in place of the diagnostics one"
# The same unit, the same document.
expect 1 again check --cppl-coverage --cppl-json -std=c++20 law_coverage.cpp
cmp -s json.out again.out || fail "the coverage document is not deterministic"

# --- every unit, and what was not verified ----------------------------------
expect 1 units check --cppl-coverage -std=c++20 law_coverage.cpp identity_law.cpp
[ "$(grep -c '^[a-z_]*\.cpp: [0-9]* entries: ' units.out)" = 2 ] || fail "not every unit's coverage was reported"
# A unit without C++L is reported, with nothing in it.
expect 0 ordinary check --cppl-coverage "$FIXTURES/hello.cpp"
grep -qF "hello.cpp: 0 entries: 0 constrained, 0 exercised and not constrained, 0 referenced only, 0 not referenced" \
    ordinary.out || fail "a unit without C++L was left out of the report"
expect 1 incomplete check --cppl-coverage -std=c++20 "$FIXTURES/negative/goto_backward.cpp"
grep -qxF "coverage is incomplete: a unit was refused before all of its claims were verified" incomplete.out ||
    fail "a partial coverage report passed for a whole one"
expect 1 incomplete_json check --cppl-coverage --cppl-json -std=c++20 "$FIXTURES/negative/goto_backward.cpp"
grep -qF '"complete": false' incomplete_json.out || fail "a partial coverage document passed for a whole one"

# --- what the option refuses -----------------------------------------------------
refusal="cppl: error: '--cppl-coverage' needs check with source input and exclusive use of stdout (omit --cppl-trust-report)"
for command in prove explain trust-report build; do
    expect 1 "refused_$command" "$command" --cppl-coverage -std=c++20 identity_law.cpp
    grep -qxF "$refusal" "refused_$command.err" || fail "'cppl $command --cppl-coverage' was not refused"
    [ ! -s "refused_$command.out" ] || fail "'cppl $command --cppl-coverage' printed a report"
done
expect 1 refused_trust check --cppl-coverage --cppl-trust-report -std=c++20 identity_law.cpp
grep -qxF "$refusal" refused_trust.err || fail "two reports were printed on one stdout"
expect 1 refused_input check --cppl-coverage
grep -qxF "$refusal" refused_input.err || fail "'--cppl-coverage' without source input was not refused"

echo "law coverage: ok"
