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
    local reason="$1"
    shift
    local report=(--cppl-trust-report)
    if [[ "$1" == -std=* ]]; then
        report+=(--cppl-emit-trust-report=wrong.json)
    fi
    if "$cppl" "${report[@]}" "$@" -o wrong > wrong.report 2> wrong.err; then
        echo "accepted an unmodeled allocation effect in $standard ($*)" >&2
        exit 1
    fi
    test ! -e wrong
    test ! -e wrong.json
    ! grep -q 'Implementation binding: *validated' wrong.report || exit 1
    ! grep -q 'Records bound:' wrong.report || exit 1
    grep -Fq "$reason" wrong.err || { cat wrong.err >&2; exit 1; }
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
        refuse DECLCOVER-031 --cppl-import-interface=client.cppli client.o replacement.o
        refuse DECLCOVER-031 "-std=$standard" "-D$variant" "$client" "$provider"
    done
    handler="$2/negative/linked_handler.cpp"
    "$clang" "-std=$standard" -c "$handler" -o query.o
    "$cppl" --cppl-import-interface=client.cppli client.o query.o -o query
    ./query
    "$cppl" "-std=$standard" "$client" "$handler" -o direct-query
    ./direct-query
    "$clang" "-std=$standard" -DINSTALL_HANDLER -c "$handler" -o install.o
    refuse std::set_new_handler --cppl-import-interface=client.cppli client.o install.o
    refuse std::set_new_handler "-std=$standard" -DINSTALL_HANDLER "$handler" "$client"
done
