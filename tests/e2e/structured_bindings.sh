#!/usr/bin/env bash
# SPEC: CONSTRUCT-112, COVERAGE-009
# A structured binding (C++ [dcl.struct.bind]) of a class of the program's own
# or of a built-in array: by value, each name is a member or element of a copy;
# by reference, of the object the initializer names. Every contract is proven
# with nothing unresolved in each language mode that has structured bindings,
# and the program runs as C++ runs it: a write through a name reaches the copy
# or the original exactly where C++ says.
# The refused counterparts are driven by `negative/structured_bindings.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/structured-bindings.XXXXXX")

# A nested reference decomposition reads or writes the original leaf,
# even if no expression ever uses the sibling record.
printf '%s\n' 'struct Point { unsigned x; unsigned y; };
struct Line { Point from; Point to; };
verified unsigned sum(Line l) ensures (result == l.from.x + l.to.y) {
    const auto& [from, to] = l;
    const auto& [x, unused_y] = from;
    const auto& [unused_x, y] = to;
    return x + y;
}
verified unsigned written(Line l) ensures (result == 12u) {
    auto& [from, to] = l;
    auto& [x, y] = from;
    x = 5u;
    to.y = 7u;
    return l.from.x + l.to.y;
}
verified unsigned followed(Line l) ensures (result == 8u) {
    auto& [from, to] = l;
    const auto& [x, y] = from;
    l.from.y = 8u;
    return y;
}
int main() {
    Line l{{1u, 2u}, {3u, 4u}};
    return sum(l) == 5u && written(l) == 12u && followed(l) == 8u ? 0 : 1;
}' > "$run/parts.cpp"

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$run/parts.cpp" -o "$run/parts" --cppl-trust-report \
        "--cppl-emit-projection=$run/erased.cpp" > "$run/parts.report"
    grep -Eq '^Assumption-free claims: +3$' "$run/parts.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/parts.report"
    "$run/parts"
    "$4" "-std=$standard" -x c++-cpp-output "$run/erased.cpp" -o "$run/erased"
    "$run/erased"

    binary="$run/structured_bindings_$standard"
    report="$run/structured_bindings_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/structured_bindings.cpp" -o "$binary" --cppl-trust-report > "$report"

    grep -Eq "^Function contracts proven: +18$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Trusted solvers: +0$" "$report"

    expected="1 2 1 7 7 2 9 9 9 5 9 8 11 10 3 1 13"
    output=$("$binary")
    if [ "$output" != "$expected" ]; then
        echo "expected the verified program to print '$expected', got '$output'" >&2
        exit 1
    fi
done
