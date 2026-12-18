#!/usr/bin/env bash
# SPEC: ARITH-002, ARITH-015, ARITH-016
set -euo pipefail
CPPL="$1"
ROOT=$(cd "$2/../.." && pwd)
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/wrapping.XXXXXX")

refuse() {
    local reason=$1
    local status=0
    cat > "$run/client.cpp"
    "$CPPL" -std=c++20 "-I$ROOT/stdlib/include" "$run/client.cpp" -c -o "$run/client.o" \
        > "$run/report" 2>&1 || status=$?
    if [[ $status != 1 || -e "$run/client.o" ]] || ! grep -Eq "$reason" "$run/report"; then
        cat "$run/report" >&2
        exit 1
    fi
}

refuse 'postcondition|counterexample' <<'CPP'
#include <cppl/wrapping.hpp>
verified int wrong()
    ensures (result == 127)
{
    return cppl::Wrapping<signed char>::add(127, 1);
}
CPP

# A wrapped value does not make the ordinary signed sum defined.
refuse 'add_fits:i32' <<'CPP'
#include <cppl/wrapping.hpp>
verified int wrong(int a, int b)
    ensures (result == a + b)
{
    return cppl::Wrapping<int>::add(a, b);
}
CPP

# Instantiating a second, partial member cannot borrow the first one's purity.
refuse 'only under a condition|signed overflow' <<'CPP'
template <class T> struct Arithmetic {
    static pure T identity(T x) { return x; }
    static pure T unchecked(T x) { return x + x; }
};
verified int bad(int x)
    ensures (result == x)
{
    return Arithmetic<int>::unchecked(Arithmetic<int>::identity(x));
}
CPP

for invalid in bool 'const int' 'volatile int' float wchar_t __int128; do
    refuse 'Wrapping requires an unqualified machine integer' <<CPP
#include <cppl/wrapping.hpp>
cppl::Wrapping<$invalid> invalid;
CPP
done
