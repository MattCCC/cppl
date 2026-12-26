#!/usr/bin/env bash
# SPEC: MEM-041, MEM-052, DEFINEDBEHAVIOR-011
set -euo pipefail

cppl="$1"
source_file="$2/negative/memory_safety/alignment.cpp"
mkdir -p "$3"
run=$(mktemp -d "$3/profile-alignment.XXXXXX")
cd "$run"

accept() {
    "$cppl" "${flags[@]}" "$@" "$source_file" -o valid > valid.report
    grep -Eq '^ +claim: +Checked memory safety' valid.report
    ./valid
}

refuse() {
    if "$cppl" "${flags[@]}" "$@" "$source_file" --cppl-emit-trust-report=wrong.json \
        -o wrong > wrong.report 2> wrong.err; then
        echo "accepted unproved alignment in $profile $standard ($*)" >&2
        exit 1
    fi
    test ! -e wrong
    test ! -e wrong.json
    ! grep -q 'Checked memory safety' wrong.report || exit 1
    if [ "$1" = -DLOCAL_ALIAS ]; then
        grep -q 'attribute on the runtime fragment is not certified' wrong.err
    else
        grep -q 'DEFINEDBEHAVIOR-011' wrong.err || { cat wrong.err >&2; exit 1; }
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    for profile in memory-safe memory-safe-strict; do
        flags=(--no-default-config "-std=$standard" "--cppl-profile=$profile" --cppl-trust-report)
        if [ "$(uname -s)" = Darwin ]; then
            flags+=(-isysroot "$(xcrun --show-sdk-path)")
        fi
        accept
        accept -DREFERENCE
        accept -DPACKED -DDIRECT
        refuse -DPACKED
        refuse -DPACKED -DREFERENCE
        refuse -DARRAY
        refuse -DWEAK_ALIAS
        refuse -DSTRONG_ALIAS
        refuse -DLOCAL_ALIAS
    done
done
