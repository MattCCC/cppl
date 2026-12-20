#!/usr/bin/env bash
# SPEC: ARITH-015, ARITH-016, ARITH-017, ERASE-003
set -euo pipefail
source "$(dirname "$0")/../support/integer_policies.sh"
integer_client wrapping "$@"

for std in c++17 c++20 c++23 c++26; do
    # Instantiating one member of a class template does not instantiate
    # the others. Only the specialization the caller uses is available.
    cat > "$run/single.cpp" <<'CPP'
#include <cppl/wrapping.hpp>
verified unsigned step(unsigned x)
    ensures (result == x + 1u)
{
    return cppl::Wrapping<unsigned>::add(x, 1u);
}
CPP
    "$CPPL" "-std=$std" "${includes[@]}" "$run/single.cpp" -c -o "$run/single.o"
done

verify_integer_client <<'CPP'
#include <cppl/wrapping.hpp>
#include <integer_pairs.hpp>
#include <type_traits>

using cppl::Wrapping;
static_assert(Wrapping<signed char>::add(127, 1) == -128);
static_assert(Wrapping<unsigned short>::mul(65535, 65535) == 1);

verified unsigned cancellation(unsigned x, unsigned y)
    ensures (result == x)
{
    return Wrapping<unsigned>::sub(Wrapping<unsigned>::add(x, y), y);
}

verified int signed_wrap()
    ensures (result == -2147483647 - 1)
{
    return Wrapping<int>::add(2147483647, 1);
}

verified signed char narrow()
    ensures (result == -2)
{
    return Wrapping<signed char>::mul(127, 2);
}

int main() {
    return cancellation(42u, ~0u) == 42u && signed_wrap() < 0 && narrow() == -2 &&
        integer_pairs::all([](auto a, auto b, auto sum, auto difference, auto product) {
            using T = decltype(a);
            using U = std::make_unsigned_t<T>;
            return static_cast<U>(Wrapping<T>::add(a, b)) == sum.bits &&
                   static_cast<U>(Wrapping<T>::sub(a, b)) == difference.bits &&
                   static_cast<U>(Wrapping<T>::mul(a, b)) == product.bits;
        }) ? 0 : 1;
}
CPP
