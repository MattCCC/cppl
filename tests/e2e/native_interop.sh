#!/usr/bin/env bash
# SPEC: FFI-001, FFI-002, FFI-003, UNSAFE-003
# A C main calls a checked C++L export. Its wrapper calls into a native
# archive twice, using C and C++ linkage. The vector crosses the C++ ABI.
set -euo pipefail

CPPL="$1"
CLANG="$4"
mkdir -p "$3"
run=$(mktemp -d "$3/native_interop.XXXXXX")
archiver=$("$CLANG" -print-prog-name=llvm-ar)
llvm_lib=$(cd "$(dirname "$CLANG")/../lib" && pwd -P)

cat > "$run/device.c" <<'C'
static unsigned calls;
unsigned sample(unsigned key) {
    ++calls;
    return key == 0 ? 7u : 300u;
}
unsigned samples(void) { return calls; }
C

cat > "$run/caller.c" <<'C'
unsigned checked_sample(unsigned);
unsigned observed_size(unsigned);
unsigned samples(void);
int main(void) {
    if (checked_sample(0) != 8u || checked_sample(1) != 100u || samples() != 2u) return 1;
    return observed_size(0) != 0u || observed_size(4) != 4u;
}
C

cat > "$run/api.hpp" <<'CPP'
#include <vector>
#if defined(TEST_LIBCXX) && !defined(_LIBCPP_VERSION)
#error expected libc++ headers
#endif
extern "C" unsigned sample(unsigned);
unsigned adjust(unsigned);
std::vector<unsigned> readings(unsigned);
CPP

cat > "$run/native.cpp" <<'CPP'
#include "api.hpp"
unsigned adjust(unsigned raw) { return raw + 1u; }
std::vector<unsigned> readings(unsigned count) { return std::vector<unsigned>(count, 7u); }
CPP

cat > "$run/wrapper.cpp" <<'CPP'
#include "api.hpp"

verified unsigned bounded(unsigned key)
    ensures (result <= 100u)
{
    unsigned raw = 0u;
    unsafe {
        raw = adjust(sample(key));
    }
    if (raw > 100u) {
        return 100u;
    }
    return raw;
}

extern "C" verified unsigned checked_sample(unsigned key)
    ensures (result <= 100u)
{
    return bounded(key);
}

verified std::size_t count(const std::vector<unsigned>& values)
    ensures (result == values.size())
{
    return values.size();
}

extern "C" unsigned observed_size(unsigned n) {
    const auto values = readings(n);
    return static_cast<unsigned>(count(values));
}
CPP

cat > "$run/refused.cpp" <<'CPP'
#include "api.hpp"
verified unsigned unwrapped(unsigned key)
    ensures (result <= 100u)
{
    return sample(key);
}

verified unsigned unwrapped_cpp(unsigned key)
    ensures (result <= 100u)
{
    return adjust(key);
}

verified unsigned unchecked(unsigned key)
    ensures (result <= 100u)
{
    unsigned raw = 0u;
    unsafe {
        raw = adjust(sample(key));
    }
    return raw;
}

verified unsigned bad_size(const std::vector<unsigned>& values)
    ensures (result > 0u)
{
    return values[0u];
}
CPP

for unit in device caller; do
    "$CLANG" -x c -std=c17 -c "$run/$unit.c" -o "$run/$unit.o"
done

for standard in c++17 c++20 c++23 c++26; do
    # These refusals need no SDK. Exercise both even on hosts that lack
    # a JVM or Node, using the native scalar types on the Linux profile.
    if "$CPPL" "-std=$standard" -c "$2/negative/foreign_scores.cpp" --cppl-trust-report \
        -o "$run/invalid.o" > "$run/scores.log" 2>&1; then
        exit 1
    fi
    test ! -f "$run/invalid.o"
    grep -Fq "verified function 'unbounded_score' does not satisfy its contract" "$run/scores.log"
    grep -Fq "call-site precondition for 'unchecked_score -> remaining' is not proven" "$run/scores.log"
    grep -Fq "verified function 'unchecked_score' does not satisfy its contract" "$run/scores.log"
    test "$(grep -c 'error \[' "$run/scores.log")" -eq 3
    for library in default libc++; do
        out="$run/$standard-$library"
        mkdir -p "$out"
        flags=("-std=$standard")
        link_flags=()
        if [ "$library" = libc++ ]; then
            flags+=(-stdlib=libc++ -DTEST_LIBCXX)
            # Some LLVM distributions install the runtime beside Clang
            # outside the system linker's default search path.
            if [ -f "$llvm_lib/libc++.so" ]; then
                link_flags+=("-L$llvm_lib" "-Wl,-rpath,$llvm_lib")
                # Some installations provide a symlink instead of a linker
                # script that groups libc++ with its C++ ABI library.
                if [ -L "$llvm_lib/libc++.so" ] && [ -f "$llvm_lib/libc++abi.so" ]; then
                    link_flags+=(-lc++abi)
                fi
            fi
        fi
        "$CLANG" "${flags[@]}" -c "$run/native.cpp" -o "$out/native.o"
        "$archiver" rcs "$out/libdevice.a" "$run/device.o" "$out/native.o"
        "$CPPL" "${flags[@]}" "$run/wrapper.cpp" "$run/caller.o" "$out/libdevice.a" "${link_flags[@]}" -o "$out/wrapper" \
            --cppl-trust-report "--cppl-emit-projection=$out/erased.cpp" > "$out/report"
        grep -Eq '^Function contracts proven: +3$' "$out/report"
        grep -Fq 'UNVERIFIED native_entry checked_sample ' "$out/report"
        grep -Fq 'UNVERIFIED native_entry observed_size ' "$out/report"
        test "$(grep -c 'UNVERIFIED native_entry ' "$out/report")" -eq 2
        grep -Eq '^Unsafe-dependent claims: +2$' "$out/report"
        grep -Eq '^Library-model-dependent claims: +1$' "$out/report"
        grep -Eq '^Assumption-free claims: +0$' "$out/report"
        grep -Eq '^Trust-dependent claims: +0$' "$out/report"
        grep -Eq '^Unresolved obligations: +0$' "$out/report"
        "$out/wrapper"
        "$CLANG" "${flags[@]}" -O2 "$out/erased.cpp" "$run/caller.o" "$out/libdevice.a" "${link_flags[@]}" -o "$out/erased"
        "$out/erased"

        status=0
        "$CPPL" "${flags[@]}" -c "$run/refused.cpp" -o "$out/refused.o" --cppl-trust-report \
            > "$out/errors" 2>&1 || status=$?
        if [ "$status" -ne 1 ] || [ -e "$out/refused.o" ] || grep -qE 'PROVEN|C\+\+L Trust Report' "$out/errors"; then
            cat "$out/errors" >&2
            exit 1
        fi
        grep -Fq "error [unsupported-semantics]: verified function 'unwrapped'" "$out/errors"
        grep -Fq "error [unsupported-semantics]: verified function 'unwrapped_cpp'" "$out/errors"
        grep -Fq "return path 'unchecked path 1' does not satisfy its contract" "$out/errors"
        grep -Fq "error [kernel-rejection]: law 'bad_size element index' is not proven" "$out/errors"
        grep -Fq "return path 'bad_size path 1' does not satisfy its contract" "$out/errors"
        test "$(grep -c 'error \[' "$out/errors")" -eq 5
    done
done
