#!/usr/bin/env bash
# SPEC: CXX-002, SRCCOMPAT-001
# Ordinary C++ compiles and runs through cppl with no source changes, in every
# supported target standard.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/ordinary.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    binary="$run/hello-$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/hello.cpp" -o "$binary"

    output=$("$binary")
    if [ "$output" != "hello" ]; then
        echo "$standard: expected 'hello', got '$output'" >&2
        exit 1
    fi
done

# SPEC: CXX-001 to CXX-004, WORD-008, WORD-015, TEMPLATE-001, TEMPLATE-002,
# ABI-001. A template specialization, a friend found by ADL and a native
# caller must select the same overload under both compilers.
cat > "$run/api.hpp" <<'CPP'
#ifdef EXPECT_MODE
static_assert(__cplusplus == EXPECT_MODE);
#endif
struct alignas(16) Packet {
    unsigned code;
    unsigned width;
    friend constexpr unsigned get(Packet packet) { return packet.code; }
};
template<class T> struct tag { static constexpr unsigned size = 0u; };
template<> struct tag<Packet> { static constexpr unsigned size = sizeof(Packet); };
template<class T> constexpr unsigned read(T x) { return get(x); }
constexpr unsigned read(unsigned x) { return x + 1u; }
#if __cplusplus >= 202302L
constexpr unsigned evaluation(unsigned code) {
    if consteval { return code + 23u; }
    else { return code; }
}
static_assert(evaluation(1u) == 24u);
#elif __cplusplus >= 202002L
consteval unsigned immediate(unsigned code) { return code + 20u; }
static_assert(immediate(1u) == 21u);
constexpr unsigned evaluation(unsigned code) { return code; }
#else
static_assert(__cplusplus == 201703L);
constexpr unsigned evaluation(unsigned code) { return code; }
#endif
#if __cplusplus >= 202002L
template<class T> concept verified = requires(T x) { get(x); };
template<class T> concept pure = requires(T x) { x + x; };
template<class T> constexpr unsigned choose(T) { return 100u; }
constexpr pure auto choose(verified auto x) { return read(x); }
template<class T> constexpr verified auto checked_packet(T value)
    requires requires { { get(value) } -> pure; }
{ return value; }
constexpr verified auto packet(unsigned code) { return checked_packet(Packet{code, tag<Packet>::size}); }
constexpr pure decltype(auto) adjust(unsigned code) { return read(code); }
#else
constexpr unsigned choose(Packet x) { return read(x); }
constexpr Packet packet(unsigned code) { return Packet{code, tag<Packet>::size}; }
constexpr unsigned adjust(unsigned code) { return read(code); }
#endif
static_assert(choose(packet(41u)) == 41u && adjust(41u) == 42u);
Packet relay(Packet, unsigned (*)(unsigned)) noexcept;
CPP
cat > "$run/provider.cpp" <<'CPP'
#include "api.hpp"
Packet relay(Packet input, unsigned (*transform)(unsigned)) noexcept {
    return packet(evaluation(transform(choose(input))));
}
CPP
cat > "$run/client.cpp" <<'CPP'
#include "api.hpp"
int main() {
    Packet (*entry)(Packet, unsigned (*)(unsigned)) noexcept = &relay;
    auto output = entry(packet(41u), &adjust);
    return output.code == 42u && output.width == sizeof(Packet) ? 0 : 1;
}
CPP
for standard in c++17 c++20 c++23 c++26; do
    case "$standard" in
        c++17) mode=201703L ;;
        c++20) mode=202002L ;;
        c++23) mode=202302L ;;
        c++26) mode=202400L ;;
    esac
    for part in client provider; do
        "$CPPL" "-std=$standard" -pedantic-errors -Werror "-DEXPECT_MODE=$mode" -c "$run/$part.cpp" \
            -o "$run/$part.cppl.o" "--cppl-emit-projection=$run/$part.runtime"
        test ! -e "$run/$part.runtime"
        "$CLANG" "-std=$standard" -pedantic-errors -Werror "-DEXPECT_MODE=$mode" -c "$run/$part.cpp" -o "$run/$part.clang.o"
    done
    "$CLANG" "$run/client.cppl.o" "$run/provider.clang.o" -o "$run/native-provider"
    "$CLANG" "$run/client.clang.o" "$run/provider.cppl.o" -o "$run/native-client"
    "$run/native-provider"
    "$run/native-client"
done

# SPEC: TEMPLATE-002, WORD-015. A constrained result remains a C++ check.
# An explicit contract in the very same scope still requires proof.
cat > "$run/rejected.cpp" <<'CPP'
#include "api.hpp"
verified auto invalid() { return 0u; }
CPP
cat > "$run/mixed.cpp" <<'CPP'
#include "api.hpp"
verified auto successor(unsigned x) ensures (result == x + 1u) { return x + 1u; }
int main() { return successor(choose(packet(41u))) == 42u ? 0 : 1; }
CPP
sed 's/result == x + 1u/result == x/' "$run/mixed.cpp" > "$run/wrong.cpp"
for standard in c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$run/mixed.cpp" -o "$run/mixed" --cppl-trust-report \
        "--cppl-emit-projection=$run/mixed.runtime" > "$run/report"
    grep -Eq '^Function contracts proven: +1$' "$run/report"
    grep -Eq '^Trust-dependent claims: +0$' "$run/report"
    grep -Fq 'constexpr verified auto packet' "$run/mixed.runtime"
    grep -Fq 'constexpr pure auto choose(verified auto x)' "$run/mixed.runtime"
    "$run/mixed"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors "$run/mixed.runtime" -o "$run/native"
    "$run/native"
    for part in rejected wrong; do
        if "$CPPL" "-std=$standard" -c "$run/$part.cpp" -o "$run/$part.o" > "$run/$part.err" 2>&1; then
            echo "unexpected acceptance of $part in $standard" >&2
            exit 1
        fi
        test ! -e "$run/$part.o"
    done
    grep -Eq 'does not satisfy|constraints not satisfied' "$run/rejected.err"
    grep -Eq "successor.*does not satisfy its contract" "$run/wrong.err"
done

echo "ordinary C++ builds and runs in c++17, c++20, c++23 and c++26"
