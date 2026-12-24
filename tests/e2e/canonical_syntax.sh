#!/usr/bin/env bash
# SPEC: FORALL-002 FORALL-003 CONTRACT-024 PROOF-018 PROOF-019 SCHEMA-077 SCHEMA-078
# The syntax decisions of 1.2.0 end to end, written only in the canonical
# spellings (fixtures/canonical_syntax.cpp): every claim is proven and
# rechecked, nothing of C++L survives erasure, and the program and its
# erased projection print the same. The precedence of the connectives is
# what makes the contracts true: read the other way, they are refused.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
RECHECK="$5"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/canonical-syntax.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    if [ -n "${2:-}" ]; then cat "$2" >&2; fi
    exit 1
}

expected="9 4 7 0"
for std in c++17 c++20 c++23; do
    "$CPPL" "-std=$std" "$FIXTURES/canonical_syntax.cpp" -o "program.$std" --cppl-emit-evidence="evidence.$std" \
        --cppl-trust-report "--cppl-emit-projection=runtime.$std.cpp" > "report.$std" 2>&1 \
        || fail "the program was refused in $std" "report.$std"
    grep -Eq '^Unresolved obligations: +0$' "report.$std" || fail "an obligation is unresolved in $std" "report.$std"
    grep -Eq '^Laws trusted: +0$' "report.$std" || fail "a Law is trusted in $std" "report.$std"
    grep -Eq '^Assumption-free claims: +12$' "report.$std" || fail "not every claim is assumption-free in $std" \
        "report.$std"
    "$RECHECK" "evidence.$std" > "recheck.$std" 2>&1 || fail "the evidence did not recheck in $std" "recheck.$std"
    grep -Eq ' 0 trusted, 0 rejected of [1-9][0-9]* obligations' "recheck.$std" \
        || fail "the recheck did not prove every obligation in $std" "recheck.$std"
    test "$("./program.$std")" = "$expected" || fail "the program printed the wrong values in $std"
    if grep -Eq '==>|<==>|\blet |\blaw |\bproof |expects|ensures|proves|@[A-Z]' "runtime.$std.cpp"; then
        fail "C++L syntax survived erasure in $std" "runtime.$std.cpp"
    fi
    "$CLANG" "-std=$std" -x c++-cpp-output "runtime.$std.cpp" -o "erased.$std"
    test "$("./erased.$std")" = "$expected" || fail "the erased program printed the wrong values in $std"
done

# refuse NAME FROM TO: the fixture with FROM written as TO is refused.
refuse() {
    local name=$1 from=$2 to=$3
    grep -Fq -- "$from" "$FIXTURES/canonical_syntax.cpp" || fail "$name: the fixture no longer writes $from"
    sed "s/$(printf '%s' "$from" | sed 's/[][\/.*^$]/\\&/g')/$(printf '%s' "$to" | sed 's/[\/&]/\\&/g')/" \
        "$FIXTURES/canonical_syntax.cpp" > "$name.cpp"
    if "$CPPL" -std=c++20 "$name.cpp" -o "$name" > "$name.log" 2>&1; then
        fail "$name was accepted"
    fi
    test ! -e "$name"
    # Well formed, and refused for what it claims.
    grep -Eq 'error \[(proof-failure|kernel-rejection)\]' "$name.log" \
        || fail "$name was not refused as an unproven claim" "$name.log"
    if grep -q 'error \[cppl-syntax\]' "$name.log"; then
        fail "$name was refused as malformed" "$name.log"
    fi
}

# `==>` grouped to the left, `<==>` bound tighter than `&&`, and a repeated
# `ensures` that the body does not meet are each refused.
refuse left_implication "(x > 0 ==> y > 0 ==> result > 0)" "((x > 0 ==> y > 0) ==> result > 0)"
refuse tight_equivalence "(result <==> (a ==> b) && (b ==> a))" "((result <==> (a ==> b)) && (b ==> a))"
refuse second_ensures "ensures (this->level <= 9 ==> result == this->level)" \
    "ensures (this->level <= 9 ==> result == this->level + 1)"
refuse inferred_binding "    let s = step(x);" "    let s = step(x + 9u);"

# The compiler's own rendering of what is owed writes `==>`, grouping
# included, and never an old spelling (an equivalence is rendered as its two
# implications).
grep -F 'note: to prove:' left_implication.log | { grep -Fq '((x > 0 ==> y > 0) ==> ' && cat > /dev/null; } \
    || fail "the goal of left_implication is not rendered with '==>'" left_implication.log
grep -F 'note: to prove:' tight_equivalence.log | { grep -Fq '((a ==> b) ==> ' && cat > /dev/null; } \
    || fail "the goal of tight_equivalence is not rendered with '==>'" tight_equivalence.log
if grep -F 'note: to prove:' ./*.log | { grep -Eq ' (<)?-> ' && cat > /dev/null; }; then
    fail "a goal is rendered with an old spelling of a connective"
fi
