#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/decided_selections.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/decided_selections.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +1$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    [ "$("$run/program")" = '1 0 0 0' ]
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    [ "$("$run/erased")" = '1 0 0 0' ]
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

# SPEC: PROOF-002, CONTRACT-002
# The path that refutes the length bound returns true, but the contract says false.
reject early_return_true <<'CPP'
verified bool fits(int width, int kind, int length)
    ensures(result == (width >= 100 && width <= 500 && kind >= 1 && kind <= 9 && length >= 1 &&
                       length <= (kind == 3 ? ((width % 3 == 0 && width % 5 != 0) || width % 7 == 0 ? 40 : 35)
                                            : (kind == 2 || kind == 5 || kind == 7 || kind == 8 ? 60 : 80))))
{
    if (width < 100 || width > 500) { return false; }
    if (kind < 1 || kind > 9) { return false; }
    if (length < 1) { return true; }
    return length <= (kind == 3 ? ((width % 3 == 0 && width % 5 != 0) || width % 7 == 0 ? 40 : 35)
                                : (kind == 2 || kind == 5 || kind == 7 || kind == 8 ? 60 : 80));
}
CPP

# The kind guard admits 10, where the contract is false and the last return is not.
reject kind_guard_too_wide <<'CPP'
verified bool fits(int width, int kind, int length)
    ensures(result == (width >= 100 && width <= 500 && kind >= 1 && kind <= 9 && length >= 1 &&
                       length <= (kind == 3 ? ((width % 3 == 0 && width % 5 != 0) || width % 7 == 0 ? 40 : 35)
                                            : (kind == 2 || kind == 5 || kind == 7 || kind == 8 ? 60 : 80))))
{
    if (width < 100 || width > 500) { return false; }
    if (kind < 1 || kind > 10) { return false; }
    if (length < 1) { return false; }
    return length <= (kind == 3 ? ((width % 3 == 0 && width % 5 != 0) || width % 7 == 0 ? 40 : 35)
                                : (kind == 2 || kind == 5 || kind == 7 || kind == 8 ? 60 : 80));
}
CPP

# The body allows kind 3 the longer length at every width, but the contract does not.
reject nested_choice_dropped <<'CPP'
verified bool fits(int width, int kind, int length)
    ensures(result == (width >= 100 && width <= 500 && kind >= 1 && kind <= 9 && length >= 1 &&
                       length <= (kind == 3 ? ((width % 3 == 0 && width % 5 != 0) || width % 7 == 0 ? 40 : 35)
                                            : (kind == 2 || kind == 5 || kind == 7 || kind == 8 ? 60 : 80))))
{
    if (width < 100 || width > 500) { return false; }
    if (kind < 1 || kind > 9) { return false; }
    if (length < 1) { return false; }
    return length <= (kind == 3 ? 40 : (kind == 2 || kind == 5 || kind == 7 || kind == 8 ? 60 : 80));
}
CPP
