#!/usr/bin/env bash
# SPEC: EQ-009, EQ-010, ARITH-003, ARITH-005, ERASE-003
set -euo pipefail
CPPL="$1"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bitvectors.XXXXXX")
cat > "$run/client.cpp" <<'CPP'
verified unsigned low_square(unsigned word)
    ensures (result <= 1u)
{
    const unsigned field = word & 63u;
    return field * field & 3u;
}

verified unsigned long long high_square(unsigned long long word)
    ensures (result != 2ull)
{
    const unsigned long long field = word >> 58;
    return field * field % 4ull;
}

verified unsigned pair_sum(unsigned a, unsigned b)
    ensures (result != 3u)
{
    unsigned x = a & 7u;
    unsigned y = b & 7u;
    return (x * x + y * y) & 3u;
}

int main() {
    for (unsigned i = 0; i < 256; ++i) {
        if (low_square(i) != i % 2 || high_square(static_cast<unsigned long long>(i) << 58) != i % 2)
            return 1;
        for (unsigned j = 0; j < 256; ++j)
            if (pair_sum(i, j) != i % 2 + j % 2)
                return 2;
    }
    return 0;
}
CPP
for pass in cold warm; do
    "$CPPL" -std=c++20 "$run/client.cpp" -o "$run/client" --cppl-trust-report \
        --cppl-proof-cache="$run/cache" --cppl-proof-cache-stats="$run/$pass.stats" \
        --cppl-emit-evidence="$run/$pass.evidence" \
        --cppl-emit-projection="$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +3$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    "$run/client"
done
grep -q '^reused 0$' "$run/cold.stats"
grep -Eq '^reused [1-9][0-9]*$' "$run/warm.stats"
grep -q '^rejected 0$' "$run/warm.stats"
grep -q '^absent 0$' "$run/warm.stats"
cmp "$run/cold.evidence" "$run/warm.evidence"
"$(dirname "$CPPL")/cppl-recheck" "$run/cold.evidence"
"$CLANG" -std=c++20 -x c++-cpp-output "$run/runtime.cpp" -o "$run/native"
"$run/native"
