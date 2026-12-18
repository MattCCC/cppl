#!/usr/bin/env bash
# SPEC: ARITH-015, ARITH-016, ARITH-017, ERASE-003
set -euo pipefail
source "$(dirname "$0")/../support/integer_policies.sh"
integer_client checked "$@"

# The flag, the low bits and the pre-write value are independent claims.
refuse "'wrong path 1' does not satisfy its contract" <<'CPP'
#include <cppl/checked.hpp>
verified int wrong()
    ensures (result == 1)
{
    int x = 0;
    if (cppl::Checked<int>::add(2147483647, 1, x)) {
        return 0;
    }
    return 1;
}
CPP

refuse "'wrong path 1' does not satisfy its contract" <<'CPP'
#include <cppl/checked.hpp>
verified unsigned wrong()
    ensures (result == 0)
{
    unsigned x = 0u;
    if (cppl::Checked<unsigned>::sub(0, 1, x)) {
        return x;
    }
    return 0;
}
CPP

refuse "'wrong path 1' does not satisfy its contract" <<'CPP'
#include <cppl/checked.hpp>
verified int wrong()
    ensures (result == 42)
{
    int x = -2147483647 - 1;
    if (cppl::Checked<int>::mul(x, -1, x)) {
        return x;
    }
    return 42;
}
CPP

refuse 'does not satisfy its contract' <<'CPP'
#include <cppl/checked.hpp>
verified int reversed(int a, int b)
    ensures (result == 0 || result == a + b)
{
    int sum = 0;
    if (cppl::Checked<int>::add(a, b, sum)) {
        return sum;
    }
    return 0;
}
CPP

reject_non_integers checked Checked
