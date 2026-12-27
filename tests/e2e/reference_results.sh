#!/usr/bin/env bash
# SPEC: EDGECASE-004, CONTRACTCOMP-013
#
# Temporaries bound to references in a verified body, and a pointer result
# (SPEC.md 16, Annex Z.4). A temporary bound to a local `const` or rvalue
# reference lives as long as the reference and is the value computed; a write
# through an rvalue reference changes the temporary and not the operand it was
# computed from; a temporary passed to a `const` reference parameter is the
# argument's value. A pointer result is proven of what its contract states,
# here that it is not null, and nothing more: the unverified caller reads
# through it on its own account. The refused twins are in
# tests/negative/reference_results.sh.
set -euo pipefail

CPPL="$1"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/reference-results.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

cat > "$run/results.cpp" <<'CPP'
#include <cstdio>

verified int twice(int x)
    expects (x < 100 && x > -100)
    ensures (result == x + x)
{
    const int& r = x + x;
    return r;
}

verified int written(int x)
    ensures (result == x)
{
    int&& r = x + 0;
    r = 5;
    return x;
}

verified int rewritten(int x)
    ensures (result == 5)
{
    int&& r = x + 0;
    r = 5;
    return r;
}

verified int pass(const int& r)
    ensures (result == r)
{
    return r;
}

verified int bound(int x)
    expects (x < 100 && x > -100)
    ensures (result == x + 1)
{
    return pass(x + 1);
}

verified int* pick(int* a)
    expects (a != nullptr)
    ensures (result != nullptr)
{
    return a;
}

int main() {
    int x = 2;
    std::printf("%d %d %d %d %d\n", twice(3), written(4), rewritten(4), bound(5), *pick(&x));
    return 0;
}
CPP

for standard in c++17 c++20 c++23 c++26; do
    # CONSTRUCT-012, CONSTRUCT-023. Forming a one-past pointer is
    # valid. A difference counts elements and retains its sign.
    "$CPPL" "-std=$standard" "$2/array_addresses.cpp" -o "$run/array" \
        --cppl-trust-report "--cppl-emit-projection=$run/array.ii" > "$run/array.log"
    grep -Eq '^Function contracts proven: +7$' "$run/array.log"
    grep -Eq '^Unresolved obligations: +0$' "$run/array.log"
    grep -Eq '^Assumption-free claims: +7$' "$run/array.log"
    "$run/array"
    "$4" "-std=$standard" -x c++-cpp-output "$run/array.ii" -o "$run/array-erased"
    "$run/array-erased"

    # CONTRACTCOMP-012. A retained reference follows its original
    # object, while a value copied at the same call keeps its value.
    "$CPPL" "-std=$standard" "$2/returned_reference.cpp" -o "$run/returned" \
        --cppl-trust-report "--cppl-emit-projection=$run/returned.ii" > "$run/returned.log"
    grep -Eq '^Function contracts proven: +5$' "$run/returned.log"
    grep -Eq '^Unresolved obligations: +0$' "$run/returned.log"
    grep -Eq '^Assumption-free claims: +5$' "$run/returned.log"
    "$run/returned"
    "$4" "-std=$standard" -x c++-cpp-output "$run/returned.ii" -o "$run/returned-erased"
    "$run/returned-erased"

    # VERIFIED-037, VERIFIED-038. Copies of confined local addresses
    # designate one current version even inside a nested scope.
    "$CPPL" "-std=$standard" "$2/local_addresses.cpp" -o "$run/addresses" \
        --cppl-trust-report "--cppl-emit-projection=$run/addresses.ii" > "$run/addresses.log"
    grep -Eq '^Function contracts proven: +4$' "$run/addresses.log"
    grep -Eq '^Unresolved obligations: +0$' "$run/addresses.log"
    grep -Eq '^Assumption-free claims: +4$' "$run/addresses.log"
    "$run/addresses"
    "$4" "-std=$standard" -x c++-cpp-output "$run/addresses.ii" -o "$run/addresses-erased"
    "$run/addresses-erased"

    report="$run/results-$standard.report"
    (cd "$run" && "$CPPL" "-std=$standard" results.cpp -o "results-$standard" --cppl-trust-report) > "$report" 2>&1 ||
        { cat "$report" >&2; fail "$standard: refused"; }
    grep -Eq "^Function contracts proven: +6$" "$report" || { cat "$report" >&2; fail "$standard: not all proven"; }
    grep -Eq "^Unresolved obligations: +0$" "$report" || { cat "$report" >&2; fail "$standard: obligations left"; }
    output=$("$run/results-$standard")
    [ "$output" = "6 4 5 6 2" ] || fail "$standard: expected '6 4 5 6 2', got '$output'"
done

echo "temporaries bound to references are the values computed, and a pointer result is proven not null"
