#!/usr/bin/env bash
# Forward reasoning in proof bodies (RFC 0024). Each `let` is checked by the
# kernel as an implication introduction eliminated at its evidence, the proof
# syntax is erased, and the remaining program is compiled and runs.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/proof-let.XXXXXX")

# SPEC: PROOF-013, PROOF-014
for standard in c++17 c++20 c++23 c++26; do
    binary="$run/proof_let_$standard"
    report="$run/proof_let_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/proof_let.cpp" -o "$binary" --cppl-trust-report > "$report"

    # Six laws by written proofs, one of them relative to the trusted law its
    # `let` names, which is the one law trusted.
    grep -Eq "^Laws proven: +6$" "$report"
    grep -Eq "^ +by a written proof: +6$" "$report"
    grep -Eq "^ +assumption-free: +5$" "$report"
    grep -Eq "^ +relative to trusted laws: +1$" "$report"
    grep -Eq "^Laws trusted: +1$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +1$" "$report"

    output=$("$binary")
    if [ "$output" != "41" ]; then
        echo "expected the verified program to print 41, got '$output'" >&2
        exit 1
    fi
done

# Without the facts the `let`s establish, the rewrites have nothing to use.
sed -e 's/^    rewrite z;$//' "$FIXTURES/proof_let.cpp" > "$run/without_rewrites.cpp"
if "$CPPL" -std=c++20 "$run/without_rewrites.cpp" -o "$run/without_rewrites" \
        > "$run/without_rewrites.log" 2>&1; then
    echo "the laws were proven without using what their lets established" >&2
    exit 1
fi
grep -q "kernel-rejection" "$run/without_rewrites.log"

# The erased program keeps no trace of the proof statements.
"$CPPL" -std=c++20 "$FIXTURES/proof_let.cpp" -o "$run/erased" "--cppl-emit-projection=$run/runtime.cpp" > /dev/null
grep -q 'identity(41u)' "$run/runtime.cpp"
if grep -qE '(^|[^a-z_])let [a-z]+ :' "$run/runtime.cpp"; then
    echo "a let statement survived erasure" >&2
    exit 1
fi

echo "let establishes and names propositions, the kernel checks each, and the program runs"
