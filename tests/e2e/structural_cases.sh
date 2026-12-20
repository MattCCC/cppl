#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/structural-cases.XXXXXX")
# SPEC: CASE-004, WORD-005. Label indices identify states by value. Exercise
# both the binding probes and the coverage check with nondecimal spellings.
cat > "$run/literal.cpp" <<'CPP'
#include <variant>
proof literal(std::variant<int, unsigned, bool> v) proves (true) {
    cases v {
        alternative < 00u > (i) => { refl; }
        alternative<0x1LL>(u) => { refl; }
        alternative<0b1'0>(b) => { refl; }
        valueless => { refl; }
    }
}
int main() { return 0; }
CPP
"$CPPL" -std=c++17 "$run/literal.cpp" -o "$run/literal" --cppl-trust-report \
    "--cppl-emit-projection=$run/label-runtime.cpp" > "$run/literal_report"
grep -Eq '^Proof declarations proven: +1$' "$run/literal_report"
grep -Eq '^Unresolved obligations: +0$' "$run/literal_report"
if grep -q '0x1LL' "$run/label-runtime.cpp"; then exit 1; fi
"$run/literal"
# 38. Every provider except std::expected is available in all three standards.
for standard in c++17 c++20 c++23 c++26; do
    # SPEC: CASE-008, CASE-009. The proof arms observe one version of the subject.
    "$CPPL" "-std=$standard" "$FIXTURES/structural_cases.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Proof declarations proven: +44$' "$run/report"
    grep -Eq '^Laws proven: +1$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    test "$("$run/program")" = '7'
    # 32. No proof construct survives into the erased translation unit.
    split='(^|[^_[:alnum:]])(cases|decompose|valueless|components|non_null)[^_[:alnum:]]*(v|o|p|t|a|n|e|inner|maybe)? *[{(]'
    if grep -qE "$split" "$run/runtime.cpp"; then
        echo "a case split or decomposition survived into the runtime program ($standard):" >&2
        grep -nE "$split" "$run/runtime.cpp" >&2
        exit 1
    fi
    if grep -q 'alternative<0>\|=> *{\|proves (\|refl;' "$run/runtime.cpp"; then
        echo "a case arm or proof survived into the runtime program ($standard):" >&2
        grep -n 'alternative<0>\|=> *{\|proves (\|refl;' "$run/runtime.cpp" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$("$run/program")"
done
# SPEC: CASE-001
# Check availability independently so a verifier failure cannot skip the case.
for standard in c++23 c++26; do
    if printf '#include <expected>\nstd::expected<unsigned, bool> value;\n' |
        "$CLANG" "-std=$standard" -x c++ -fsyntax-only - > /dev/null 2>&1; then
        "$CPPL" "-std=$standard" "$FIXTURES/expected_cases.cpp" -o "$run/expected" \
            --cppl-trust-report "--cppl-emit-projection=$run/expected_runtime.cpp" > "$run/expected_report"
        grep -Eq '^Proof declarations proven: +11$' "$run/expected_report"
        grep -Eq '^Trusted external axioms: +0$' "$run/expected_report"
        test "$("$run/expected")" = '5'
        if grep -q 'alternative<0>\|=> *{\|proves (\|refl;' "$run/expected_runtime.cpp"; then
            echo 'a case arm or proof survived into the std::expected runtime program:' >&2
            grep -n 'alternative<0>\|=> *{\|proves (\|refl;' "$run/expected_runtime.cpp" >&2
            exit 1
        fi
        "$CLANG" "-std=$standard" -x c++-cpp-output "$run/expected_runtime.cpp" -o "$run/expected_erased"
        test "$("$run/expected_erased")" = "$("$run/expected")"
        echo 'std::expected decomposes and erases'
    else
        echo 'std::expected unavailable in this standard library; provider correctly not exercised'
    fi
done
# 13. Adding an alternative must invalidate a proof that was exhaustive before.
sed 's/using Aliased = std::variant<int, bool>;/using Aliased = std::variant<int, bool, unsigned>;/' \
    "$FIXTURES/structural_cases.cpp" > "$run/added.cpp"
if "$CPPL" "$run/added.cpp" -o "$run/added" > "$run/added.log" 2>&1; then
    echo 'a newly added variant alternative was silently absorbed' >&2
    exit 1
fi
test ! -e "$run/added"
grep -q "non-exhaustive cases: 'alternative<2>' has no arm" "$run/added.log"
if grep -q PROVEN "$run/added.log"; then
    echo 'the program with a newly added variant alternative was described as proven' >&2
    cat "$run/added.log" >&2
    exit 1
fi
# 13. The same holds for a field added to a product.
sed 's/^    int y;$/    int y;\n    bool z;/' "$FIXTURES/structural_cases.cpp" > "$run/field.cpp"
if "$CPPL" "$run/field.cpp" -o "$run/field" > "$run/field.log" 2>&1; then
    echo 'a newly added product field was silently absorbed' >&2
    exit 1
fi
test ! -e "$run/field"
grep -q 'product binds 3 value(s), but this arm names 2' "$run/field.log"
echo 'structural cases verify, survive erasure, and reject added alternatives and fields'
