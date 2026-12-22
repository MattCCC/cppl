#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/settled_refutation.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/settled_refutation.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +1$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    [ "$("$run/program")" = '7 5 0 0' ]
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    [ "$("$run/erased")" = '7 5 0 0' ]
done

reject() {
    local name="$1"
    cat > "$run/$name.cpp"
    if "$CPPL" -std=c++17 "$run/$name.cpp" -c -o "$run/$name.o" > "$run/$name.log" 2>&1; then
        echo "a contract the body does not meet was accepted: $name" >&2
        exit 1
    fi
    [ ! -e "$run/$name.o" ]
    grep -q error "$run/$name.log"
}

# SPEC: EQ-010, CASE-015
# A listed value the switch leaves to its default, where the contract says 7.
reject label_missing <<'CPP'
verified int weight(int code)
    ensures((code < 2 || code > 15 ==> result == 0) &&
            (code == 2 || code == 4 || code == 6 || code == 8 || code == 10 || code == 12 || code == 14 ==>
             result == 7) &&
            (code == 3 || code == 9 || code == 15 ==> result == 5))
{
    switch (code) {
    case 2: case 4: case 6: case 8: case 10: case 14: return 7;
    case 3: case 9: case 15: return 5;
    default: return 0;
    }
}
CPP

# A value outside the range the default returns 7 for, where the contract says 0.
reject default_wrong <<'CPP'
verified int weight(int code)
    ensures((code < 2 || code > 15 ==> result == 0) &&
            (code == 2 || code == 4 || code == 6 || code == 8 || code == 10 || code == 12 || code == 14 ==>
             result == 7) &&
            (code == 3 || code == 9 || code == 15 ==> result == 5))
{
    switch (code) {
    case 2: case 4: case 6: case 8: case 10: case 12: case 14: return 7;
    case 3: case 9: case 15: return 5;
    default: return code > 15 ? 7 : 0;
    }
}
CPP

# A label listed for 5 that the switch returns 7 for.
reject label_in_the_wrong_group <<'CPP'
verified int weight(int code)
    ensures((code < 2 || code > 15 ==> result == 0) &&
            (code == 2 || code == 4 || code == 6 || code == 8 || code == 10 || code == 12 || code == 14 ==>
             result == 7) &&
            (code == 3 || code == 9 || code == 15 ==> result == 5))
{
    switch (code) {
    case 2: case 4: case 6: case 8: case 10: case 12: case 14: case 15: return 7;
    case 3: case 9: return 5;
    default: return 0;
    }
}
CPP
