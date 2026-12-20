#!/usr/bin/env bash
# SPEC: TU-005, TU-008, FFI-001, FFI-003, TUBOUND-002, TUBOUND-005
set -euo pipefail

CPPL="$1"
SOURCE="$2/c_interop"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
cd "$(mktemp -d "$WORK/c-refusals.XXXXXX")"

refuse() {
    local reason="$1"
    shift
    if "$@" >stdout.log 2>stderr.log; then
        echo "Unexpected success: $*" >&2
        exit 1
    fi
    if ! grep -Fq -- "$reason" stderr.log; then
        cat stderr.log >&2
        exit 1
    fi
}

# The default C dialect would miss this failure. Both option orders
# must apply the selected C standard independently of the C++ standard.
"$CPPL" -std=c17 --cppl-emit-erased-header=c17.h "$SOURCE/invalid_c23.h"
test -s c17.h
for flag in -std=c23 --std=c23; do
    refuse 'not accepted by Clang as C' "$CPPL" "$flag" -std=c++20 \
        --cppl-emit-erased-header=bad.h "$SOURCE/invalid_c23.h"
    test ! -e bad.h
done
refuse 'not accepted by Clang as C' "$CPPL" -std=c++17 --std c23 \
    --cppl-emit-erased-header=bad.h "$SOURCE/invalid_c23.h"
test ! -e bad.h
refuse 'invalid value' "$CPPL" -std=c_invalid --cppl-emit-erased-header=bad.h "$SOURCE/bridge.h"
test ! -e bad.h

refuse 'verified' "$CLANG" -x c -std=c17 -fsyntax-only "$SOURCE/client.c"
"$CPPL" -std=c17 --cppl-emit-erased-header=bridge.h "$SOURCE/bridge.h"
cp "$SOURCE/client.c" client.c
cp client.c client.cpp
"$CPPL" -x c -std=c17 -c client.cpp -o control.o
test -s control.o
refuse 'not allowed with' "$CPPL" -x c++ -std=c17 -c client.c -o bad.o
test ! -e bad.o

# A stale successful C++ build cannot supply evidence for a new native TU.
reason='native inputs alone cannot import C++L contracts or produce verification artifacts'
for source in client.c client.cpp; do
    "$CPPL" -c "$SOURCE/bridge.cpp" -o bridge.o --cppl-emit-interface=old.cppli \
        --cppl-emit-trust-report=old.json
    test -s old.cppli
    test -s old.json
    flags=(-std=c17)
    if [[ $source == client.cpp ]]; then
        flags+=(-x c)
    fi
    refuse "$reason" "$CPPL" "${flags[@]}" -c "$source" -o bad.o \
        --cppl-emit-interface=old.cppli --cppl-emit-trust-report=old.json
    test ! -e old.cppli
    test ! -e old.json
    refuse "$reason" "$CPPL" "${flags[@]}" -c "$source" -o bad.o --cppl-import-interface=missing.cppli
    refuse "$reason" "$CPPL" "${flags[@]}" -c "$source" -o bad.o --cppl-emit-projection=bad.projection
    test ! -e bad.projection
    test ! -e bad.o
done
refuse "$reason" "$CPPL" -x c -c client.cpp -o bad.o --cppl-emit-evidence=bad.evidence
test ! -e bad.evidence
refuse 'a native input alone' "$CPPL" -x c -c client.cpp -o bad.o --cppl-trust-report
test ! -e bad.o
refuse "$reason" "$CPPL" trust-report --cppl-json -x c client.cpp
test ! -s stdout.log
for command in check prove explain; do
    refuse "$reason" "$CPPL" "$command" -x c client.cpp
done
