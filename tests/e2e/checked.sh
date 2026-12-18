#!/usr/bin/env bash
# SPEC: ARITH-015, ARITH-016, ARITH-017, ERASE-003
set -euo pipefail
source "$(dirname "$0")/../support/integer_policies.sh"
integer_client checked "$@"

verify_integer_client <<'CPP'
#include <cppl/checked.hpp>
#include <integer_pairs.hpp>
#include <type_traits>

using cppl::Checked;

constexpr bool checked_constant() {
    signed char x = 127;
    return Checked<signed char>::add(x, 1, x) && x == -128;
}
static_assert(checked_constant());

verified int guarded(int a, int b)
    ensures (result == 0 || result == a + b)
{
    int sum = 0;
    if (Checked<int>::add(a, b, sum)) {
        return 0;
    }
    return sum;
}

verified bool sub_borrow(unsigned a, unsigned b, unsigned& out)
    ensures (result == (a < b) && out == a - b)
{
    return Checked<unsigned>::sub(a, b, out);
}

verified int past_limit()
    ensures (result == -2147483647 - 1)
{
    int x = -2147483647 - 1;
    if (Checked<int>::mul(x, -1, x)) {
        return x;
    }
    return 0;
}

int main() {
    unsigned out = 1u;
    return guarded(2147483647, 1) == 0 && guarded(1, 2) == 3 && past_limit() < 0 &&
           sub_borrow(0u, 1u, out) && out == ~0u &&
           integer_pairs::all([](auto a, auto b, auto sum, auto difference, auto product) {
               using T = decltype(a);
               using U = std::make_unsigned_t<T>;
               T residue = a;
               return Checked<T>::add(a, b, residue) == sum.overflow && static_cast<U>(residue) == sum.bits &&
                      Checked<T>::sub(a, b, residue) == difference.overflow && static_cast<U>(residue) == difference.bits &&
                      Checked<T>::mul(a, b, residue) == product.overflow && static_cast<U>(residue) == product.bits &&
                      cppl::add_overflows(a, b) == sum.overflow &&
                      cppl::sub_overflows(a, b) == difference.overflow &&
                      cppl::mul_overflows(a, b) == product.overflow;
           }) ? 0 : 1;
}
CPP
