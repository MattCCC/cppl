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
    "$cppl" "-std=$standard" -O0 -c "$fixtures/shared_body.cpp" -o body.o --cppl-emit-evidence=body.ev \
        --cppl-emit-interface=body.cppli
    "$recheck" body.ev > body.rechecked
    grep -Eq ' 0 trusted, 0 rejected of [1-9][0-9]* obligations' body.rechecked
    grep -Eq '^definition .*part.* [a-f0-9]{64}$' body.cppli
    "$cppl" "-std=$standard" -O2 -c "$fixtures/shared_main.cpp" -o main.o --cppl-emit-interface=main.cppli
    "$cppl" "-std=$standard" -O2 -DDIFFERENT_BODY -c "$fixtures/shared_main.cpp" -o other.o \
        --cppl-emit-interface=other.cppli
    body=(--cppl-import-interface=body.cppli body.o)
    other=(--cppl-import-interface=other.cppli other.o)
    "$cppl" "${body[@]}" --cppl-import-interface=main.cppli main.o -o separate
    ./separate
    "$cppl" "-std=$standard" -O2 "${body[@]}" "$fixtures/shared_main.cpp" -o mixed
    ./mixed
    # A second object may define the same weak symbol even if the
    # command imports no interface for it. Keep the copy at -O0.
    "$cppl" "-std=$standard" -O0 -DDIFFERENT_BODY -c "$fixtures/shared_main.cpp" -o unbound.o
    if "$cppl" --cppl-trust-report unbound.o "${body[@]}" -o wrong > wrong.report 2> wrong.err; then
        echo "accepted an unchecked copy of part in $standard" >&2
        exit 1
    fi
    test ! -e wrong
    ! grep -q 'Implementation binding: *validated' wrong.report || exit 1
    grep -q 'unbound.o.*part.*no definition record' wrong.err || { cat wrong.err >&2; exit 1; }
    for mode in separate reverse mixed; do
        case "$mode" in
            separate) inputs=("${body[@]}" "${other[@]}") ;;
            reverse) inputs=("${other[@]}" "${body[@]}") ;;
            mixed) inputs=("-std=$standard" -O2 -DDIFFERENT_BODY "${body[@]}" "$fixtures/shared_main.cpp") ;;
        esac
        if "$cppl" --cppl-trust-report "${inputs[@]}" -o wrong > wrong.report 2> wrong.err; then
            echo "accepted conflicting definitions in $mode $standard" >&2
            exit 1
        fi
        test ! -e wrong
        ! grep -q 'Implementation binding: *validated' wrong.report || exit 1
        grep -q 'cannot establish a common implementation.*part' wrong.err || { cat wrong.err >&2; exit 1; }
        grep -q 'body.cppli' wrong.err
    done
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
