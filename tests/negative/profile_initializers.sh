#!/usr/bin/env bash
# SPEC: MEM-036, MEM-037
set -euo pipefail

cppl="$1"
source_file="$2/negative/memory_safety/initializers.cpp"
requirements="$2/negative/memory_safety/initializer_requirements.cpp"
mkdir -p "$3"
run=$(mktemp -d "$3/profile-initializers.XXXXXX")
cd "$run"

for standard in c++17 c++20 c++23 c++26; do
    for profile in memory-safe memory-safe-strict; do
        flags=(--no-default-config "-std=$standard" "--cppl-profile=$profile" --cppl-trust-report -c)
        if [ "$(uname -s)" = Darwin ]; then
            flags+=(-isysroot "$(xcrun --show-sdk-path)")
        fi
        "$cppl" "${flags[@]}" "$source_file" -o valid.o > valid.report
        grep -Eq '^ +claim: +Checked memory safety' valid.report
        if "$cppl" "${flags[@]}" -DINVALID "$source_file" --cppl-emit-trust-report=wrong.json \
            -o wrong.o > wrong.report 2> wrong.err; then
            echo "accepted invalid static initializers in $profile $standard" >&2
            exit 1
        fi
        test ! -e wrong.o
        test ! -e wrong.json
        ! grep -q 'Checked memory safety' wrong.report || exit 1
        for variable in zero shadow; do
            grep -Fq "'$variable' is not covered: its initializer calls '__builtin_clzg'" wrong.err ||
                { cat wrong.err >&2; exit 1; }
        done
        for variable in shifted overflow indexed; do
            grep -Fq "'$variable' is not covered: its initializer contains integer arithmetic" wrong.err ||
                { cat wrong.err >&2; exit 1; }
        done
        if [[ $standard != c++17 ]]; then
            "$cppl" "${flags[@]}" "$requirements" -o requirements.o > requirements.report
            grep -Eq '^ +claim: +Checked memory safety' requirements.report
            if "$cppl" "${flags[@]}" -DINVALID "$requirements" --cppl-emit-trust-report=leaked.json \
                -o leaked.o > leaked.report 2> leaked.err; then
                echo "accepted an evaluated use next to a requirement in $profile $standard" >&2
                exit 1
            fi
            test ! -e leaked.o
            test ! -e leaked.json
            ! grep -q 'Checked memory safety' leaked.report || exit 1
            grep -Fq "'selected' is not covered: its initializer refers to the function 'read_value'" leaked.err ||
                { cat leaked.err >&2; exit 1; }
            grep -Fq "'invoked' is not covered: its initializer calls 'read_value'" leaked.err ||
                { cat leaked.err >&2; exit 1; }
        fi
    done
done
