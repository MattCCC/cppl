#!/usr/bin/env bash
# SPEC: DECLCOVER-031, STDMODEL-013, BIND-008
set -euo pipefail

cppl="$1"
fixtures="$2/link_binding"
clang="$4"
recheck="$5"
mkdir -p "$3"
run=$(mktemp -d "$3/linked-allocation.XXXXXX")
cd "$run"

refuse() {
    if "$cppl" --cppl-trust-report "$@" -o wrong > wrong.report 2> wrong.err; then
        echo "accepted global replacement $variant in $standard" >&2
        exit 1
    fi
    test ! -e wrong
    ! grep -q 'Implementation binding: *validated' wrong.report || exit 1
    grep -q 'DECLCOVER-031' wrong.err || { cat wrong.err >&2; exit 1; }
}

for standard in c++17 c++20 c++23 c++26; do
    provider="$fixtures/allocation_provider.cpp"
    client="$fixtures/allocation.cpp"
    "$cppl" "-std=$standard" -c "$client" -o client.o --cppl-emit-interface=client.cppli \
        --cppl-emit-evidence=client.ev
    "$recheck" client.ev > checked
    grep -Eq ' 0 trusted, 0 rejected of [1-9][0-9]* obligations' checked
    "$clang" "-std=$standard" -c "$provider" -o provider.o
    "$cppl" --cppl-import-interface=client.cppli client.o provider.o -o valid
    ./valid
    "$cppl" "-std=$standard" "$client" "$provider" -o direct
    ./direct
    for variant in REPLACE_NEW REPLACE_DELETE; do
        "$clang" "-std=$standard" "-D$variant" -c "$provider" -o replacement.o
        refuse --cppl-import-interface=client.cppli client.o replacement.o
        refuse "-std=$standard" "-D$variant" "$client" "$provider"
    done
done
