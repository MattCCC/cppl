#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/called_implications.XXXXXX")
cases_begin "$run/cases"

proven() {
    local standard="$1"
    local base="$run/proven.$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/called_implications.cpp" -o "$base.program" \
        --cppl-trust-report "--cppl-emit-projection=$base.runtime.cpp" > "$base.report"
    grep -Eq '^Function contracts proven: +7$' "$base.report"
    grep -Eq '^Unresolved obligations: +0$' "$base.report"
    grep -Eq '^Trusted external axioms: +0$' "$base.report"
    [ "$("$base.program")" = '1 0 1 0 0 1 0 1 0 1 0 1 0' ]
    "$CLANG" "-std=$standard" -x c++-cpp-output "$base.runtime.cpp" -o "$base.erased"
    [ "$("$base.erased")" = '1 0 1 0 0 1 0 1 0 1 0 1 0' ]
}

for standard in c++17 c++20 c++23 c++26; do
    case_run proven "$standard"
done

refused() {
    local name="$1" standard="$2"
    local base="$run/$name.$standard"
    if "$CPPL" "-std=$standard" "$run/$name.cpp" -c -o "$base.o" > "$base.log" 2>&1; then
        echo "a contract the body does not meet was accepted: $name ($standard)" >&2
        exit 1
    fi
    [ ! -e "$base.o" ]
    grep -q error "$base.log"
}

reject() {
    local name="$1"
    cat > "$run/$name.cpp"
    for standard in c++17 c++20 c++23 c++26; do
        case_run refused "$name" "$standard"
    done
}

# SPEC: CALL-001, CONTRACT-002, PROOF-002
# The caller bounds shelves 6 and 9 by 25, where `room` concludes 20.
reject group_value_wrong <<'CPP'
verified int room(int tier, int shelf)
    ensures((shelf < 1 || shelf > 9 ==> result == 0) && result >= 0 && result <= 50 &&
            (shelf == 1 || shelf == 4 || shelf == 7 ==> result == 50) &&
            (shelf == 2 || shelf == 5 || shelf == 8 ==> result == 40) &&
            (shelf == 3 && tier % 3 == 0 ==> result == 45) && (shelf == 3 && tier % 3 != 0 ==> result == 35) &&
            (shelf == 6 || shelf == 9 ==> result == 20))
{
    switch (shelf) {
    case 1: case 4: case 7: return 50;
    case 2: case 5: case 8: return 40;
    case 3: return tier % 3 == 0 ? 45 : 35;
    case 6: case 9: return 20;
    default: return 0;
    }
}

verified bool holds(int tier, int shelf, int count)
    ensures(result == (tier >= 1 && tier <= 40 && shelf >= 1 && shelf <= 9 && count >= 1 &&
                       count <= (shelf == 3 ? (tier % 3 == 0 ? 45 : 35)
                                            : (shelf == 6 || shelf == 9
                                                   ? 25
                                                   : (shelf == 2 || shelf == 5 || shelf == 8 ? 40 : 50)))))
{
    if (tier < 1 || tier > 40) { return false; }
    if (shelf < 1 || shelf > 9) { return false; }
    if (count < 1) { return false; }
    return count <= room(tier, shelf);
}
CPP

# A count of zero passes every guard the body keeps, where the contract says false.
reject guard_missing <<'CPP'
verified int room(int tier, int shelf)
    ensures((shelf < 1 || shelf > 9 ==> result == 0) && result >= 0 && result <= 50 &&
            (shelf == 1 || shelf == 4 || shelf == 7 ==> result == 50) &&
            (shelf == 2 || shelf == 5 || shelf == 8 ==> result == 40) &&
            (shelf == 3 && tier % 3 == 0 ==> result == 45) && (shelf == 3 && tier % 3 != 0 ==> result == 35) &&
            (shelf == 6 || shelf == 9 ==> result == 20))
{
    switch (shelf) {
    case 1: case 4: case 7: return 50;
    case 2: case 5: case 8: return 40;
    case 3: return tier % 3 == 0 ? 45 : 35;
    case 6: case 9: return 20;
    default: return 0;
    }
}

verified bool holds(int tier, int shelf, int count)
    ensures(result == (tier >= 1 && tier <= 40 && shelf >= 1 && shelf <= 9 && count >= 1 &&
                       count <= (shelf == 3 ? (tier % 3 == 0 ? 45 : 35)
                                            : (shelf == 6 || shelf == 9
                                                   ? 20
                                                   : (shelf == 2 || shelf == 5 || shelf == 8 ? 40 : 50)))))
{
    if (tier < 1 || tier > 40) { return false; }
    if (shelf < 1 || shelf > 9) { return false; }
    return count <= room(tier, shelf);
}
CPP

# `room` no longer states the value of shelves 2, 5 and 8, so nothing gives it.
reject group_unstated <<'CPP'
verified int room(int tier, int shelf)
    ensures((shelf < 1 || shelf > 9 ==> result == 0) && result >= 0 && result <= 50 &&
            (shelf == 1 || shelf == 4 || shelf == 7 ==> result == 50) &&
            (shelf == 3 && tier % 3 == 0 ==> result == 45) && (shelf == 3 && tier % 3 != 0 ==> result == 35) &&
            (shelf == 6 || shelf == 9 ==> result == 20))
{
    switch (shelf) {
    case 1: case 4: case 7: return 50;
    case 2: case 5: case 8: return 40;
    case 3: return tier % 3 == 0 ? 45 : 35;
    case 6: case 9: return 20;
    default: return 0;
    }
}

verified bool holds(int tier, int shelf, int count)
    ensures(result == (tier >= 1 && tier <= 40 && shelf >= 1 && shelf <= 9 && count >= 1 &&
                       count <= (shelf == 3 ? (tier % 3 == 0 ? 45 : 35)
                                            : (shelf == 6 || shelf == 9
                                                   ? 20
                                                   : (shelf == 2 || shelf == 5 || shelf == 8 ? 40 : 50)))))
{
    if (tier < 1 || tier > 40) { return false; }
    if (shelf < 1 || shelf > 9) { return false; }
    if (count < 1) { return false; }
    return count <= room(tier, shelf);
}
CPP

# Shelf 7 moves to the group of 40, so the shelves the caller's choices leave
# for 50 are no longer the ones `room` gives 50.
reject last_group_moved <<'CPP'
verified int room(int tier, int shelf)
    ensures((shelf < 1 || shelf > 9 ==> result == 0) && result >= 0 && result <= 50 &&
            (shelf == 1 || shelf == 4 ==> result == 50) &&
            (shelf == 2 || shelf == 5 || shelf == 7 || shelf == 8 ==> result == 40) &&
            (shelf == 3 && tier % 3 == 0 ==> result == 45) && (shelf == 3 && tier % 3 != 0 ==> result == 35) &&
            (shelf == 6 || shelf == 9 ==> result == 20))
{
    switch (shelf) {
    case 1: case 4: return 50;
    case 2: case 5: case 7: case 8: return 40;
    case 3: return tier % 3 == 0 ? 45 : 35;
    case 6: case 9: return 20;
    default: return 0;
    }
}

verified bool holds(int tier, int shelf, int count)
    ensures(result == (tier >= 1 && tier <= 40 && shelf >= 1 && shelf <= 9 && count >= 1 &&
                       count <= (shelf == 3 ? (tier % 3 == 0 ? 45 : 35)
                                            : (shelf == 6 || shelf == 9
                                                   ? 20
                                                   : (shelf == 2 || shelf == 5 || shelf == 8 ? 40 : 50)))))
{
    if (tier < 1 || tier > 40) { return false; }
    if (shelf < 1 || shelf > 9) { return false; }
    if (count < 1) { return false; }
    return count <= room(tier, shelf);
}
CPP
cases_end
