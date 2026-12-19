#!/usr/bin/env bash
# SPEC: LAW-007, TU-004, PROOF-002, VERIFIED-001
set -euo pipefail
sdk=$(dirname "$0")
tool=$1
lib=$2
work=$(mktemp -d "$3/sdk.XXXXXX")
"$4" -std=c17 -Wall -Wextra -Werror "$sdk/c/submit.c" -L"$lib" -lcpplvir -o "$work/submit"
export LD_LIBRARY_PATH="$lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
printf '%s\n' '{"jsonrpc":"2.0","id":"c","method":"capabilities","params":{}}' |
    "$work/submit" | grep -F '"cppl-vir-capabilities-1"' >/dev/null
clients=("$work/submit")
if command -v rustc >/dev/null; then
    rustc --edition=2021 -Dwarnings --crate-name cppl_vir --crate-type rlib "$sdk/rust/src/lib.rs" \
        -o "$work/libcppl_vir.rlib"
    rustc --edition=2021 -Dwarnings "$sdk/rust/examples/submit.rs" --extern "cppl_vir=$work/libcppl_vir.rlib" \
        -L "native=$lib" -o "$work/rust"
    clients+=("$work/rust")
elif [[ "${CPPL_VIR_REQUIRE_SDK:-}" = 1 ]]; then
    echo "Missing rustc" >&2
    exit 1
fi
if command -v node >/dev/null && node -e 'process.exit(process.features.typescript ? 0 : 1)'; then
    node "$sdk/conformance.ts" "$tool" "${clients[@]}"
else
    echo "Node with TypeScript stripping unavailable" >&2
    if [[ "${CPPL_VIR_REQUIRE_SDK:-}" = 1 ]]; then exit 1; fi
    exit 77
fi
