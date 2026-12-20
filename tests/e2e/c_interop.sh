#!/usr/bin/env bash
# SPEC: TU-005, TU-006, TU-008, FFI-001, FFI-011, BIND-002, BIND-004, BIND-007
set -euo pipefail

CPPL="$1"
SOURCE="$2/c_interop"
WORK="$3"
CLANG="$4"
if [[ $(uname -s) != Linux || $(uname -m) != x86_64 ]] || ! command -v gcc >/dev/null; then
    echo "The Linux x86-64 C ABI matrix requires GCC and Clang."
    exit 77
fi

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/c-interop.XXXXXX")
strict=(-O2 -Wall -Wextra -Werror -pedantic-errors)
for cpp in c++17 c++20 c++23 c++26; do
    mkdir "$run/$cpp"
    cd "$run/$cpp"
    # Keep the annotated and installed header trees separate. Native
    # compilers receive exactly the header a downstream user installs.
    cp "$SOURCE/bridge.cpp" "$SOURCE/client.c" .
    "$CPPL" "-std=$cpp" -fPIC -O2 -c "$SOURCE/bridge.cpp" -o bridge.o \
        --cppl-emit-interface=bridge.cppli --cppl-trust-report > bridge.report
    grep -Eq '^Function contracts proven: +1$' bridge.report
    grep -Fq 'UNVERIFIED native_entry bridge_clip ' bridge.report
    grep -Fq 'UNVERIFIED indirect_call bridge_apply::visit ' bridge.report
    "$CPPL" --emit-static-lib bridge.o -o libbridge.a --cppl-import-interface=bridge.cppli \
        --cppl-emit-interface=archive.cppli
    "$CPPL" -shared bridge.o -o libbridge.so --cppl-import-interface=bridge.cppli \
        --cppl-emit-interface=shared.cppli

    for dialect in c90 c99 c11 c17 c23; do
        echo "$cpp with $dialect"
        "$CPPL" "-std=$cpp" --std "$dialect" --cppl-emit-erased-header=bridge.h "$SOURCE/bridge.h"
        "$CPPL" "-std=$dialect" "--std=$cpp" --cppl-emit-erased-header=again.h "$SOURCE/bridge.h"
        cmp bridge.h again.h
        "$CLANG" "-std=$cpp" -fPIC -O2 -c bridge.cpp -o plain.o
        cmp bridge.o plain.o
        "$CPPL" "-std=$dialect" "${strict[@]}" -MD -MF client.d -c client.c -o client.o
        grep -Fq bridge.h client.d
        "$CLANG" -x c "-std=$dialect" "${strict[@]}" -c client.c -o clang.o
        cmp client.o clang.o
        # GCC 13 calls its draft C23 mode c2x. Run finalized C23 on Clang.
        gcc_std="$dialect"
        if [[ $dialect == c23 ]] && ! gcc -std=c23 -x c -E /dev/null >/dev/null 2>&1; then
            gcc_std=c2x
        fi
        gcc "-std=$gcc_std" "${strict[@]}" -c client.c -o gcc.o
        for library in libbridge.a libbridge.so; do
            for object in client.o gcc.o; do
                gcc "$object" "./$library" -o client
                ./client
            done
        done
    done

    for kind in archive shared; do
        library=libbridge.a
        if [[ $kind == shared ]]; then
            library=libbridge.so
        fi
        "$CPPL" "-std=$cpp" -c "$SOURCE/consumer.cpp" -o consumer.o --cppl-trust-report \
            "--cppl-import-interface=$kind.cppli" --cppl-emit-interface=consumer.cppli > "$kind.compile"
        grep -Eq '^Function contracts proven: +1$' "$kind.compile"
        grep -Eq '^Implementation binding: +conditional' "$kind.compile"
        "$CPPL" client.o consumer.o "./$library" -o combined --cppl-trust-report \
            "--cppl-import-interface=$kind.cppli" --cppl-import-interface=consumer.cppli > "$kind.link"
        grep -Eq '^Interfaces bound to inputs: +2$' "$kind.link"
        grep -Eq '^  bound: +contract of bridge_clip ' "$kind.link"
        ./combined
    done
    grep -Eq '^Loaded implementation: +none relied on is loaded at run time' archive.link
    grep -Eq '^Loaded implementation: +assumed' shared.link
done

# Mixed builds switch languages per input. The .cpp includes the original.
"$CPPL" -x c client.c -x none "$SOURCE/bridge.cpp" -o mixed
./mixed
cp client.c client.cpp
"$CPPL" -std=c17 "${strict[@]}" -fsyntax-only client.c -x c client.cpp
"$CPPL" --std=c17 "${strict[@]}" -fsyntax-only -xc client.cpp -x none client.c
"$CPPL" --std c17 -E client.c -o client.i
"$CPPL" -std=c17 -c client.i -o preprocessed.o
gcc preprocessed.o libbridge.a -o preprocessed
./preprocessed
