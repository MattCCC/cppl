#!/usr/bin/env bash
# SPEC: ARITH-015, ARITH-016, ARITH-017, ERASE-003
set -euo pipefail
CPPL="$1"
ROOT=$(cd "$2/../.." && pwd)
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/wrapping.XXXXXX")
includes=("-I$ROOT/stdlib/include" "-I$ROOT/tests/property")

cat > "$run/client.cpp" <<'CPP'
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

for std in c++17 c++20 c++23; do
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
    "$CPPL" "-std=$std" "${includes[@]}" "$run/client.cpp" -o "$run/client" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +[1-9]' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    "$run/client"
    "$CLANG" "-std=$std" -x c++-cpp-output "$run/runtime.cpp" -o "$run/native"
    "$run/native"
done
