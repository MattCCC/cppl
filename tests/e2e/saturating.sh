#!/usr/bin/env bash
# SPEC: ARITH-015, ARITH-016, ARITH-017, ERASE-003
set -euo pipefail
source "$(dirname "$0")/../support/integer_policies.sh"
integer_client saturating "$@"

verify_integer_client <<'CPP'
#include <cppl/saturating.hpp>
#include <integer_pairs.hpp>
#include <limits>

using cppl::Saturating;
static_assert(Saturating<signed char>::add(-128, -1) == -128);
static_assert(Saturating<unsigned short>::sub(0, 1) == 0);
static_assert(Saturating<int>::mul(std::numeric_limits<int>::min(), -1) == std::numeric_limits<int>::max());

verified unsigned saturating_sum(unsigned a, unsigned b)
    ensures (result >= a && result >= b)
{
    return Saturating<unsigned>::add(a, b);
}

verified unsigned saturating_difference(unsigned a, unsigned b)
    ensures (result == (a < b ? 0u : a - b))
{
    return Saturating<unsigned>::sub(a, b);
}

verified int signed_product()
    ensures (result == 2147483647)
{
    return Saturating<int>::mul(-2147483647 - 1, -1);
}

verified signed char low_product()
    ensures (result == -128)
{
    return Saturating<signed char>::mul(100, -2);
}

int main() {
    return saturating_sum(~0u, 2u) == ~0u && saturating_difference(1u, 2u) == 0u &&
           signed_product() == 2147483647 && low_product() == -128 &&
           integer_pairs::all([](auto a, auto b, auto sum, auto difference, auto product) {
               using T = decltype(a);
               return Saturating<T>::add(a, b) == sum.clamped &&
                      Saturating<T>::sub(a, b) == difference.clamped &&
                      Saturating<T>::mul(a, b) == product.clamped;
           }) ? 0 : 1;
}
CPP
