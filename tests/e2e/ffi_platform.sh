#!/usr/bin/env bash
# SPEC: FFI-001, FFI-002, FFI-003, FFI-008, FFI-011, ABI-001, ABI-002
# SPEC: CONSTRUCT-104, COVERAGE-080, VERIFIED-042, INTERACT-018, EDGECASE-095
set -euo pipefail
if [ "$(uname -s)" != Linux ] || [ "$(uname -m)" != x86_64 ]; then
    echo "The GNU assembly and POSIX runtime test requires Linux x86-64" >&2
    exit 77
fi
cppl="$1"
fixtures="$2"
clang="$4"
mkdir -p "$3"
work=$(mktemp -d "$3/platform.XXXXXX")
cd "$work"

refuse() {
    local name="$1" reason="$2" rc=0
    shift 2
    "$cppl" "-std=$standard" "$@" -c "$fixtures/negative/$name.cpp" -o bad.o \
        --cppl-emit-interface=bad.cppli --cppl-emit-trust-report=bad.json --cppl-trust-report > refused 2>&1 || rc=$?
    if [ "$rc" -ne 1 ] || [ -e bad.o ] || [ -e bad.json ] || [ -e bad.cppli ] ||
        grep -Eq 'PROVEN|C\+\+L Trust Report' refused || ! grep -Fq "$reason" refused; then
        cat refused >&2
        exit 1
    fi
}

"$clang" -x c -std=c17 -c "$fixtures/interop/platform_caller.c" -o caller.o
for standard in c++17 c++20 c++23 c++26; do
    "$cppl" "-std=$standard" -O2 "$fixtures/interop/platform.cpp" caller.o -o checked \
        --cppl-emit-projection=runtime.cpp --cppl-trust-report --cppl-emit-trust-report=report.json > report
    grep -Eq '^Function contracts proven: +3$' report
    grep -Eq '^Unsafe-dependent claims: +3$' report
    grep -Eq '^Assumption-free claims: +0$' report
    grep -Eq '^Trust-dependent claims: +0$' report
    grep -Fq 'UNVERIFIED external_call read ' report
    grep -Fq 'UNVERIFIED assembly ' report
    grep -Fq 'UNVERIFIED native_entry observed ' report
    grep -Fq '"kind": "assembly"' report.json
    grep -Fq '"name": "read"' report.json
    ./checked
    "$clang" "-std=$standard" -O2 runtime.cpp caller.o -o erased
    ./erased

    refuse ffi_assembly_jump 'asm goto with possible jumps'
    refuse ffi_assembly_ms 'Microsoft inline assembly with unknown control flow' -fasm-blocks
    refuse ffi_assembly_output "may change parameter 'p' itself"
    refuse ffi_assembly_value "return path 'unchanged path 1' does not satisfy its contract"
    refuse ffi_platform_read "does not satisfy its contract"
done
