#!/usr/bin/env bash
# SPEC: MEM-036, MEM-041, MEM-042, MEM-043, MEM-044
set -euo pipefail

cppl="$1"
fixtures="$2/negative/memory_safety"
mkdir -p "$3"
run=$(mktemp -d "$3/profile-definitions.XXXXXX")
cd "$run"

for standard in c++17 c++20 c++23 c++26; do
    for profile in memory-safe memory-safe-strict; do
        flags=(--no-default-config "-std=$standard" "--cppl-profile=$profile" --cppl-trust-report)
        if [ "$(uname -s)" = Darwin ]; then
            flags+=(-isysroot "$(xcrun --show-sdk-path)")
        fi
        sources=("$fixtures/shared_body.cpp" "$fixtures/shared_main.cpp")
        "$cppl" "${flags[@]}" "${sources[@]}" -o valid > valid.report
        grep -Eq '^ +claim: +Checked memory safety' valid.report
        ./valid
        for order in first second; do
            if [ "$order" = second ]; then
                sources=("${sources[1]}" "${sources[0]}")
            fi
            if "$cppl" "${flags[@]}" -DDIFFERENT_BODY "${sources[@]}" --cppl-emit-trust-report=wrong.json \
                -o wrong > wrong.report 2> wrong.err; then
                echo "accepted conflicting definitions in $profile $standard ($order)" >&2
                exit 1
            fi
            test ! -e wrong
            test ! -e wrong.json
            ! grep -q 'Checked memory safety' wrong.report || exit 1
            grep -q 'cannot establish a common implementation.*part' wrong.err || { cat wrong.err >&2; exit 1; }
            grep -q 'shared_body.cpp' wrong.err
            grep -q 'shared_main.cpp' wrong.err
        done
    done
done
