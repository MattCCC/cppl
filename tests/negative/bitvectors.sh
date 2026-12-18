#!/usr/bin/env bash
# SPEC: EQ-009, EQ-010, ARITH-003, ARITH-005
set -euo pipefail
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bitvectors.XXXXXX")
for expr in 'x & 63u' 'x >> 26' 'x & 511u'; do
    cat > "$run/client.cpp" <<CPP
verified unsigned wrong(unsigned x)
    ensures (result != 1u)
{
    const unsigned field = $expr;
    return field * field % 4u;
}
CPP
    status=0
    "$CPPL" -std=c++20 -c "$run/client.cpp" -o "$run/wrong.o" > "$run/log" 2>&1 || status=$?
    if [[ $status != 1 || -e "$run/wrong.o" ]] || ! grep -q 'does not satisfy its contract' "$run/log"; then
        cat "$run/log" >&2
        exit 1
    fi
done
