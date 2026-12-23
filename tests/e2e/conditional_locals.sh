#!/usr/bin/env bash
# SPEC: VERIFIED-019, VERIFIED-020, VERIFIED-024, VERIFIED-027, ERASE-005
# Locals given a conditional that the returned value reads in another order
# than they are written, in one branch only, through another local, or never.
# Every return path is proven and the function's contract is composed from
# them, the independent checker accepts the evidence, and the program runs as
# its contracts state and erases as written. What the arms of an unread local
# call, and what its type requires, stays proven. The false twins are in
# `negative/conditional_locals.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
RECHECK="$5"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/conditional-locals.XXXXXX")

expected='5 5 0
8 8
12 21
0 4 9
4 10
0 1 1
1 2
7 9
11 22
0 0
0 1
0 12
6 1'

fail() {
    echo "$1" >&2
    exit 1
}

for standard in c++17 c++20 c++23 c++26; do
    base="$run/$standard"
    if ! "$CPPL" "-std=$standard" "$FIXTURES/conditional_locals.cpp" -o "$base.program" --cppl-trust-report \
        "--cppl-emit-projection=$base.runtime.ii" "--cppl-emit-evidence=$base.ev" \
        > "$base.report" 2> "$base.err"; then
        cat "$base.err" >&2
        fail "the conditional locals were refused ($standard)"
    fi
    for line in 'Function contracts proven: +14' 'Unresolved obligations: +0' 'Laws trusted: +0'; do
        grep -Eq "^$line\$" "$base.report" || { cat "$base.report" >&2; fail "the report does not state '$line'"; }
    done
    output=$("$base.program")
    [ "$output" = "$expected" ] || fail "the program printed '$output', not what its contracts state ($standard)"

    "$RECHECK" "$base.ev" > "$base.checked" || { cat "$base.checked" >&2; fail "evidence was rejected ($standard)"; }
    grep -Eq '^cppl-recheck: 82 proven assumption-free, .* 0 trusted, 0 rejected of 82 obligations' "$base.checked" ||
        { tail -1 "$base.checked" >&2; fail "not every obligation was rechecked ($standard)"; }

    # An unread local is part of the program.
    for written in 'unsigned lo = a < b ? a : b;' 'unsigned called = x > 0u ? positive(x) : 0u;' \
        'Small crossed = p && x < 10u ? x : 9u;'; do
        grep -Fq "$written" "$base.runtime.ii" || fail "the erased program lost: $written ($standard)"
    done
    "$CLANG" "-std=$standard" -x c++-cpp-output "$base.runtime.ii" -o "$base.erased"
    [ "$("$base.erased")" = "$expected" ] || fail "the erased program printed something else ($standard)"
done

# Each path is an obligation of its own. A local that a later condition reads
# (`is_nine`) adds none, and an arm that chooses again adds one for each of
# its own outcomes (`same_choice`).
paths() {
    grep -c "return path $1 path " "$run/c++20.report" || true
}
for count in spread:4 repeated:8 digit_unless_zero:2 is_nine:2 before_a_branch:4 through_a_sum:4 same_choice:12 \
    second_of:4 unread:4; do
    [ "$(paths "${count%:*}")" -eq "${count#*:}" ] ||
        fail "${count%:*} has $(paths "${count%:*}") return paths, not ${count#*:}"
done

# The precondition the unread local owes, and the membership in its type.
for owed in 'call-site precondition unread -> positive' 'refinement membership unread -> Small'; do
    grep -Fq "$owed" "$run/c++20.report" || fail "the report does not list '$owed'"
done
echo 'functions with conditional locals are proven in whatever order, and wherever, the locals are read'
