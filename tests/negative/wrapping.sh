#!/usr/bin/env bash
# SPEC: ARITH-015, ARITH-016, ARITH-017, ERASE-003
set -euo pipefail
source "$(dirname "$0")/../support/integer_policies.sh"
integer_client wrapping "$@"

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

reject_non_integers wrapping Wrapping
