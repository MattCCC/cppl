#!/usr/bin/env bash
# SPEC: ARITH-014, FFI-001, FFI-002, FFI-003, ABI-001, ABI-002, UNSAFE-003
set -euo pipefail
cppl="$1"
fixtures="$2"
clang="$4"
mkdir -p "$3"
cd "$(mktemp -d "$3/wasm.XXXXXX")"

skip() {
    echo "$1" >&2
    exit 77
}
"$clang" --print-targets > targets
grep -q 'wasm32' targets || skip "Clang lacks the WebAssembly backend"
if [ "$5" = runtime ]; then
    command -v node >/dev/null || skip "no WebAssembly embedder"
    linker=$("$clang" -print-prog-name=wasm-ld)
    command -v "$linker" >/dev/null || skip "no wasm-ld"
fi

refuse() {
    local pattern="$1" status=0
    shift
    "$cppl" "${flags[@]}" "$@" -c -o invalid.o --cppl-emit-trust-report=bad.json \
        --cppl-trust-report > refused 2>&1 || status=$?
    if [ "$status" -ne 1 ] || [ -f invalid.o ] || [ -f bad.json ] ||
        grep -qE 'PROVEN|C\+\+L Trust Report' refused || ! grep -Fq "$pattern" refused; then
        cat refused >&2
        exit 1
    fi
}

cat > foreign.cpp <<'CPP'
extern "C" __attribute__((import_module("sensor"), import_name("read"))) int sample(int) noexcept;
verified int foreign(int key) ensures (result >= 0) { return sample(key); }
CPP

for standard in c++17 c++20 c++23 c++26; do
    flags=("-std=$standard" -ffreestanding -nostdlib -fno-exceptions -fno-rtti)
    target=--target=wasm32-unknown-unknown
    if [ "$5" = runtime ]; then
        "$cppl" "${flags[@]}" "$target" -Wl,--no-entry "$fixtures/interop/meter.cpp" \
            -o checked.wasm --cppl-emit-projection=runtime.cpp
        "$clang" "${flags[@]}" "$target" -Wl,--no-entry -O2 runtime.cpp -o erased.wasm
        node "$fixtures/interop/meter.cjs" checked.wasm erased.wasm
        continue
    fi

    "$cppl" "${flags[@]}" "$target" -c "$fixtures/interop/meter.cpp" -o checked.o \
        --cppl-trust-report --cppl-emit-trust-report=build.json --cppl-emit-projection=runtime.cpp > report
    grep -Fq '"target": "wasm32-unknown-unknown"' build.json
    grep -Fq "\"language\": \"${standard/%26/2c} -fno-rtti -fno-exceptions\"" build.json
    grep -Fq 'UNVERIFIED external_call sample ' report
    grep -Fq 'UNVERIFIED native_entry bounded ' report
    grep -Eq '^Function contracts proven: +2$' report
    grep -Eq '^Unsafe-dependent claims: +1$' report
    grep -Eq '^Assumption-free claims: +1$' report
    "$clang" "${flags[@]}" "$target" -c runtime.cpp -o erased.o
    cmp checked.o erased.o

    # Identical program, opposite proof outcome. A host-width proof must
    # never be reusable for the other data model.
    "$cppl" "${flags[@]}" "$target" -c "$fixtures/target/wrapped.cpp" -o wrapped.o
    refuse "does not satisfy its contract" "$target" "$fixtures/target/widened.cpp"
    "$cppl" "${flags[@]}" --target=wasm64-unknown-unknown -c "$fixtures/target/widened.cpp" -o widened.o
    refuse "does not satisfy its contract" --target=wasm64-unknown-unknown "$fixtures/target/wrapped.cpp"
    # Each control compiles first at its own width. Vary one property at
    # a time so an unrelated failure cannot satisfy the refusal check.
    for model in 32 64; do
        if [ "$model" = 32 ]; then
            other=64
            control=wrapped
        else
            other=32
            control=widened
        fi
        for definition in __CHAR_BIT__=16 __INT_WIDTH__=64 __SIZEOF_INT__=8 \
            __{POINTER,LONG,SIZE,PTRDIFF,INTPTR,UINTPTR}_WIDTH__="$other" \
            __SIZEOF_{POINTER,LONG,SIZE_T,PTRDIFF_T}__="$((other / 8))"; do
            refuse "inconsistent WebAssembly data model" "--target=wasm$model-unknown-unknown" \
                "-D$definition" "$fixtures/target/$control.cpp"
        done
    done
    refuse "verified function 'foreign'" "$target" foreign.cpp
    refuse "return path 'unguarded path 1' does not satisfy its contract" "$target" "$fixtures/negative/wasm_unguarded.cpp"
done
