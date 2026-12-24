#!/usr/bin/env bash
# SPEC: CASE-021, CASE-022. Check continuation obligations, then compare erased execution.
# Case splits on a runtime path (SPEC.md 20.7): verified in every standard mode,
# erased to empty statements, and the program the same as the one written
# without them.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/case-split.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/case_split.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Proof declarations proven: +1$' "$run/report"
    grep -Eq '^Function contracts proven: +14$' "$run/report"
    # A split walked once per path reaching it owes its omissions on each path.
    grep -Eq '^Omitted cases proven: +27$' "$run/report"
    grep -Eq '^Impossible paths proven: +1$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    test "$("$run/program")" = '1 1 1 1 0 5 1 3 1 1 1 1'

    # SPEC: ERASE-016
    # Nothing of any split survives in the program the fixture's own text
    # becomes, and the one written as the body of an unbraced `if` leaves a `;`.
    start=$(grep -n -m 1 '^enum class Mode' "$run/runtime.cpp" | cut -d: -f1)
    tail -n "+$start" "$run/runtime.cpp" > "$run/own.cpp"
    split_word='(^|[^_[:alnum:]])(cases|decompose|omit|components|unnamed|non_null|contradiction)([^_[:alnum:]]|$)'
    if grep -Eq "$split_word" "$run/own.cpp"; then
        echo "a split survived into the program the fixture's own text becomes ($standard):" >&2
        grep -nE "$split_word" "$run/own.cpp" >&2
        exit 1
    fi
    if grep -q '[^<]=>' "$run/own.cpp"; then
        echo "a case arm survived into the program the fixture's own text becomes ($standard):" >&2
        grep -n '[^<]=>' "$run/own.cpp" >&2
        exit 1
    fi
    unbraced=$(awk '/if \(flag\)/ { armed = 1; next } armed && /[^[:space:]]/ { print; exit }' "$run/own.cpp")
    grep -Eq '^[[:space:]]*;$' <<< "$unbraced"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$("$run/program")"
done

# SPEC: CASE-017, CASE-021, CASE-022, TEMPLATE-001, REFINE-019, CLASS-008
# What a split needs of its subject's type is written beside its function. It is
# no function to verify, whatever refinement types and instantiated templates
# the unit holds, and it stands before the declaration, in any class.
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/case_split_helpers.cpp" -o "$run/helpers" \
        --cppl-trust-report "--cppl-emit-projection=$run/helpers.cpp" > "$run/helpers.report"
    grep -Eq '^Proof declarations proven: +1$' "$run/helpers.report"
    grep -Eq '^Function contracts proven: +13$' "$run/helpers.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/helpers.report"
    grep -Eq '^Trusted external axioms: +0$' "$run/helpers.report"
    "$run/helpers"
    if grep -q '__cppl_split' "$run/helpers.cpp"; then
        echo "what a split needs of its subject's type reached the program ($standard)" >&2
        exit 1
    fi
done

# SPEC: WORD-012
# Where `cases` names a type, the statement is a declaration with a braced
# initializer, as C++ reads it, and the implementation says it is not a split.
"$CPPL" -std=c++20 "$FIXTURES/case_split_as_cpp_name.cpp" -o "$run/named" > "$run/named.log" 2>&1
grep -q "'cases' is also a name in this translation unit, so this statement is ordinary C++, not a case split" \
    "$run/named.log"
test "$("$run/named")" = '4 5'

echo 'case splits on runtime paths verify, erase to empty statements, and leave C++ uses of the word alone'
