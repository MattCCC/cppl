#!/usr/bin/env bash
# Verification a project opts into: contracts written through the project's own
# macros, empty for every other compiler and expanding to C++L syntax in the
# build that defines the switch.
#
# SPEC: 3.2 (a macro may expand into C++L syntax), WORD-009
#
# Without the switch the file is ordinary C++, by Clang alone or by C++L, and
# nothing is checked: a false contract builds there too. With it, each annotated
# function is verified, a false contract is refused, and the program runs the
# same.
set -euo pipefail
CPPL="$1"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/optional-annotations.XXXXXX")
fail() {
    echo "$1" >&2
    exit 1
}

cat > "$run/contracts.h" <<'CPP'
#pragma once
#if defined(PROJECT_VERIFY)
#define PROJECT_VERIFIED verified
#define PROJECT_EXPECTS(...) expects(__VA_ARGS__)
#define PROJECT_ENSURES(...) ensures(__VA_ARGS__)
#else
#define PROJECT_VERIFIED
#define PROJECT_EXPECTS(...)
#define PROJECT_ENSURES(...)
#endif
CPP

cat > "$run/money.cpp" <<'CPP'
#include "contracts.h"
#include <cstdint>
#include <cstdio>

PROJECT_VERIFIED std::int64_t add_minor(std::int64_t a, std::int64_t b)
    PROJECT_EXPECTS(a >= 0 && b >= 0 && a <= 1000000000000 && b <= 1000000000000)
    PROJECT_ENSURES(result == a + b && result >= a)
{
    return a + b;
}

int main() {
    std::printf("%lld\n", static_cast<long long>(add_minor(150, 275)));
    return 0;
}
CPP
sed 's/PROJECT_ENSURES(result == a + b \&\& result >= a)/PROJECT_ENSURES(result < a + b)/' \
    "$run/money.cpp" > "$run/money_false.cpp"
grep -q 'PROJECT_ENSURES(result < a + b)' "$run/money_false.cpp" || fail 'the false twin was not written'

for standard in c++17 c++20; do
    "$CLANG" "-std=$standard" -pedantic-errors -Werror "$run/money.cpp" -o "$run/plain"
    [ "$("$run/plain")" = 425 ] || fail "Clang alone did not build the ordinary program in $standard"
    "$CLANG" "-std=$standard" -pedantic-errors -Werror "$run/money_false.cpp" -o "$run/plain_false" ||
        fail "Clang alone refused the false twin in $standard, which it cannot check"

    "$CPPL" "-std=$standard" "$run/money.cpp" -o "$run/unswitched" --cppl-trust-report > "$run/unswitched.log" 2>&1 ||
        fail "C++L without the switch refused ordinary C++ in $standard"
    grep -Eq '^Function contracts proven: +0$' "$run/unswitched.log" ||
        fail "C++L without the switch verified something in $standard"

    if ! "$CPPL" "-std=$standard" -DPROJECT_VERIFY "$run/money.cpp" -o "$run/verified" --cppl-trust-report \
        > "$run/verified.log" 2>&1; then
        cat "$run/verified.log" >&2
        fail "C++L with the switch did not verify in $standard"
    fi
    grep -Eq '^Function contracts proven: +1$' "$run/verified.log" || fail "the contract was not proven in $standard"
    grep -Eq '^Unresolved obligations: +0$' "$run/verified.log" || fail "an obligation stayed open in $standard"
    [ "$("$run/verified")" = 425 ] || fail "the verified program does not run the same in $standard"

    if "$CPPL" "-std=$standard" -DPROJECT_VERIFY "$run/money_false.cpp" -o "$run/verified_false" \
        > "$run/false.log" 2>&1; then
        fail "C++L with the switch accepted a false contract in $standard"
    fi
    [ ! -e "$run/verified_false" ] || fail "the false twin produced a program in $standard"
    grep -Fq 'money_false.cpp:9:12: error [kernel-rejection]: return path' "$run/false.log" || {
        cat "$run/false.log" >&2
        fail "the false contract was not refused at its return in $standard"
    }
    grep -Fq 'does not satisfy its contract' "$run/false.log" || fail "the refusal names no contract in $standard"
done
echo 'contracts behind a project switch verify where it is defined and leave ordinary C++ elsewhere'
