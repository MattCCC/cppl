#!/usr/bin/env bash
# SPEC: FFI-001, FFI-003, FFI-008, FFI-011, ABI-001, ABI-002
# Optional SDKs are test subjects. Neither runtime builds the compiler.
set -euo pipefail
cppl="$1"
fixtures="$2/interop"
clang="$4"
mkdir -p "$3"
cd "$(mktemp -d "$3/foreign.XXXXXX")"

skip() {
    echo "$1" >&2
    exit 77
}

[ "$(uname -s)" = Linux ] || skip "this shared-library test uses the Linux ABI"
case "$5" in
    jni)
        jdk="${JAVA_HOME:-}"
        if [ -z "$jdk" ]; then
            command -v javac >/dev/null || skip "no javac"
            jdk=$(dirname "$(dirname "$(readlink -f "$(command -v javac)")")")
        fi
        [ -x "$jdk/bin/java" ] && [ -x "$jdk/bin/javac" ] && [ -f "$jdk/include/linux/jni_md.h" ] ||
            skip "no Linux JDK with JNI headers"
        "$jdk/bin/javac" -h . -d . "$fixtures/Scores.java"
        flags=(-I. -isystem "$jdk/include" -isystem "$jdk/include/linux")
        source=jni.cpp
        symbol=Java_Scores_first
        contract=bounded_score
        suffix=so
        execute() {
            "$jdk/bin/java" -Xcheck:jni -cp . Scores "$PWD/$1"
        }
        ;;
    napi)
        command -v node >/dev/null || skip "no Node runtime"
        prefix=$(dirname "$(dirname "$(readlink -f "$(command -v node)")")")
        headers="${NODE_INCLUDE_DIR:-$prefix/include/node}"
        [ -f "$headers/node_api.h" ] || skip "no Node-API headers"
        flags=(-isystem "$headers" -DNAPI_VERSION=8)
        source=addon.cpp
        symbol=napi_register_module_v1
        contract=remaining
        suffix=node
        execute() {
            node "$fixtures/addon.cjs" "$PWD/$1"
        }
        ;;
    *) exit 1 ;;
esac

nm=$("$clang" -print-prog-name=llvm-nm)
for standard in c++17 c++20 c++23 c++26; do
    options=("-std=$standard" -fno-exceptions -fPIC -fvisibility=hidden -shared "${flags[@]}")
    "$cppl" "${options[@]}" "$fixtures/$source" -o "checked.$suffix" \
        --cppl-emit-projection=runtime.cpp --cppl-trust-report --cppl-emit-trust-report=report.json > report
    grep -Fq "UNVERIFIED native_entry $symbol " report
    grep -Fq "\"language\": \"${standard/%26/2c} -fno-exceptions\"" report.json
    grep -Fq '"kind": "native_entry"' report.json
    grep -Fq "\"name\": \"$symbol\"" report.json
    grep -Fq '"status": "UNVERIFIED"' report.json
    grep -Eq '^Function contracts proven: +1$' report
    grep -Fq "contract of $contract (" report
    grep -Eq '^Assumption-free claims: +1$' report
    "$clang" "${options[@]}" -O2 runtime.cpp -o "erased.$suffix"
    for artifact in "checked.$suffix" "erased.$suffix"; do
        "$nm" --dynamic --defined-only "$artifact" > symbols
        grep -Eq " T $symbol$" symbols
        execute "$artifact"
    done
done
