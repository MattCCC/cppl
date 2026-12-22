#!/usr/bin/env bash
# A `bool` splits into the cases `true` and `false` (SPEC.md 20.1): each arm
# has its own fact, the arms stand in any order, a case the context excludes is
# omitted by contradiction, and a split on a runtime path erases. A label named
# twice, a missing label, a swapped fact, the labels on another type, a binder
# and an omission nothing excludes are refused at their position.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
RECHECK="$5"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bool-cases.XXXXXX")

# SPEC: CASE-003, CASE-004, CASE-006, CASE-017
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/bool_cases.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Proof declarations proven: +5$' "$run/report"
    grep -Eq '^Function contracts proven: +1$' "$run/report"
    grep -Eq '^Laws trusted: +0$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    test "$("$run/program")" = '1'
    if grep -q 'cases b\|cases flag\|true =>\|omit false\|flip_twice' "$run/runtime.cpp"; then
        echo "a case split or proof survived into the runtime program ($standard):" >&2
        grep -n 'cases b\|cases flag\|true =>\|omit false\|flip_twice' "$run/runtime.cpp" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$("$run/program")"
done

# The independent checker accepts every split.
"$CPPL" -std=c++20 -fsyntax-only "$FIXTURES/bool_cases.cpp" "--cppl-emit-evidence=$run/cases.ev" > /dev/null
"$RECHECK" "$run/cases.ev" > "$run/recheck"
grep -Fq "0 rejected of" "$run/recheck"
grep -Fq " 0 trusted," "$run/recheck"

# SPEC: CASE-004, CASE-005, CASE-006
if "$CPPL" -std=c++20 -fsyntax-only "$FIXTURES/negative/bool_cases.cpp" > "$run/refused.log" 2>&1; then
    echo "a malformed split of a bool was accepted" >&2
    exit 1
fi
for refusal in "18:9: error [elaboration]: duplicate case 'true'" \
    "29:5: error [proof-failure]: non-exhaustive cases: 'false' has no arm" \
    "43:13: error [proof-failure]: 'h' has no matching premise to stand for" \
    "62:9: error [elaboration]: 'true' is not a case of 'Mode'" \
    "76:9: error [elaboration]: case 'true' binds 0 value(s), but this arm names 1" \
    "103:9: error [proof-failure]: omitted case 'false' is not shown to be impossible"; do
    if ! grep -Fq -- "bool_cases.cpp:$refusal" "$run/refused.log"; then
        echo "expected: $refusal" >&2
        cat "$run/refused.log" >&2
        exit 1
    fi
done
echo 'bool cases verify, erase and refuse malformed splits'
