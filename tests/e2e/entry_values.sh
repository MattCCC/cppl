#!/usr/bin/env bash
# `old(e)` in a postcondition (SPEC.md 11.4, VERIFIED-031): every contract of
# the fixture is proven over the entry values the function was called with, a
# caller instantiates each at the arguments it passed, and the program the
# build produces has no trace of the form.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/entry-values.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/entry_values.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +17$' "$run/report"
    grep -Eq '^Call preconditions proven: +5$' "$run/report"
    grep -Eq '^Assumption-free claims: +17$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Laws trusted: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    test "$("$run/program")" = '42 2 1 5 25 4 8 9 103 0 7 3 3'
    # Line markers name source files, whose paths may contain any word.
    program=$(grep -v '^# [0-9]' "$run/runtime.cpp")
    if grep -Fq '$' <<< "$program"; then
        echo 'the entry-value marker survived erasure' >&2
        exit 1
    fi
    for clause in 'old(pair.second)' 'old(balance)' 'old(account.balance)' 'old(cells[0])' 'old(n)'; do
        if grep -Fq "$clause" <<< "$program"; then
            echo "a postcondition's entry value survived erasure: $clause" >&2
            exit 1
        fi
    done
    # The body's own call of the function named `old` is the program's.
    grep -Fq 'return old(x);' <<< "$program"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror \
        "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = '42 2 1 5 25 4 8 9 103 0 7 3 3'
    "$CPPL" "-std=$standard" "$FIXTURES/entry_aliases.cpp" -o "$run/aliases" \
        --cppl-trust-report > "$run/aliases.report"
    grep -Eq '^Function contracts proven: +5$' "$run/aliases.report"
    grep -Eq '^Assumption-free claims: +5$' "$run/aliases.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/aliases.report"
    "$run/aliases"
    # VERIFIED-039. Exercise coinciding and distinct arguments at runtime.
    "$CPPL" "-std=$standard" "$FIXTURES/record_fields.cpp" -o "$run/fields" \
        --cppl-trust-report "--cppl-emit-projection=$run/fields.ii" > "$run/fields.report"
    grep -Eq '^Function contracts proven: +3$' "$run/fields.report"
    grep -Eq '^Assumption-free claims: +3$' "$run/fields.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/fields.report"
    "$run/fields"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/fields.ii" -o "$run/fields-erased"
    "$run/fields-erased"
done

# A caller in another unit instantiates the entry values at the arguments it
# passes, from the statement the defining unit's interface records.
cat > "$run/bump.hpp" <<'CPP'
#pragma once
verified void bump(unsigned& x)
    expects (x < 10u)
    ensures (x == old(x) + 1u);
CPP
cat > "$run/bump.cpp" <<'CPP'
#include "bump.hpp"
verified void bump(unsigned& x)
    expects (x < 10u)
    ensures (x == old(x) + 1u)
{
    x = x + 1u;
}
CPP
cat > "$run/client.cpp" <<'CPP'
#include "bump.hpp"
verified unsigned twice(unsigned start)
    expects (start < 5u)
    ensures (result == start + 2u)
{
    unsigned value = start;
    bump(value);
    bump(value);
    return value;
}
int main() {
    return static_cast<int>(twice(1u));
}
CPP
sed -e 's/start + 2u/start + 1u/' "$run/client.cpp" > "$run/wrong_client.cpp"
"$CPPL" -std=c++20 -c "$run/bump.cpp" -o "$run/bump.o" "--cppl-emit-interface=$run/bump.cppli" > "$run/bump.log"
grep -Fq 'entry c:@F@bump#&i#' "$run/bump.cppli"
"$CPPL" -std=c++20 -c "$run/client.cpp" -o "$run/client.o" "--cppl-import-interface=$run/bump.cppli" \
    --cppl-trust-report > "$run/client.log"
grep -Eq '^Function contracts proven: +1$' "$run/client.log"
grep -Eq '^Function contracts imported: +1$' "$run/client.log"
if "$CPPL" -std=c++20 -c "$run/wrong_client.cpp" -o "$run/wrong_client.o" \
    "--cppl-import-interface=$run/bump.cppli" > "$run/wrong_client.log" 2>&1; then
    echo 'a caller relying on more than an imported entry-value contract states was accepted' >&2
    exit 1
fi
grep -Fq "error [kernel-rejection]: return path 'twice path 1' does not satisfy its contract" "$run/wrong_client.log"
echo 'entry values verified with no runtime representation'
