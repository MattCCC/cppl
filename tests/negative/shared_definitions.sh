#!/usr/bin/env bash
# SPEC: BIND-001, BIND-005, BIND-006. Each source verifies in isolation.
# Their inline bodies must agree before the linker selects either copy.
set -euo pipefail

cppl="$1"
fixtures="$2/negative/memory_safety"
recheck="$5"
mkdir -p "$3"
run=$(mktemp -d "$3/shared-definitions.XXXXXX")
cd "$run"

for standard in c++17 c++20 c++23 c++26; do
    flags=("-std=$standard" --cppl-trust-report)
    "$cppl" "-std=$standard" -c "$2/link_binding/replaceable.cpp" -o unrelated.o \
        --cppl-emit-interface=unrelated.cppli
    "$cppl" "-std=$standard" -c "$fixtures/shared_body.cpp" -o body.o --cppl-emit-evidence=body.ev
    "$recheck" body.ev > body.rechecked
    grep -Eq ' 0 trusted, 0 rejected of [1-9][0-9]* obligations' body.rechecked
    for mode in direct imported; do
        if [ "$mode" = imported ]; then
            flags+=(--cppl-import-interface=unrelated.cppli unrelated.o)
        fi
        sources=("$fixtures/shared_body.cpp" "$fixtures/shared_main.cpp")
        "$cppl" "${flags[@]}" "${sources[@]}" -o valid > valid.report
        ./valid
        for optimization in -O0 -O2; do
            if "$cppl" "${flags[@]}" "$optimization" -DDIFFERENT_BODY "${sources[@]}" \
                --cppl-emit-trust-report=wrong.json -o wrong > wrong.report 2> wrong.err; then
                echo "accepted conflicting definitions in $mode $standard ($optimization)" >&2
                exit 1
            fi
            test ! -e wrong
            test ! -e wrong.json
            ! grep -q 'Implementation binding: *validated' wrong.report || exit 1
            grep -q 'cannot establish a common implementation.*part' wrong.err || { cat wrong.err >&2; exit 1; }
            grep -q 'shared_body.cpp' wrong.err
            grep -q 'shared_main.cpp' wrong.err
            sources=("${sources[1]}" "${sources[0]}")
        done
    done
done
