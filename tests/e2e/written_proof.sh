#!/usr/bin/env bash
# A developer writes the proof. It is elaborated into explicit proof evidence,
# the kernel checks that evidence, the proof is erased, and the remaining
# program is compiled and runs.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/proof.XXXXXX")

binary="$run/written_proof"
report="$run/written_proof.report"

# SPEC: PROOF-003, PROOF-004
"$CPPL" -std=c++17 "$FIXTURES/written_proof.cpp" -o "$binary" --cppl-trust-report > "$report"

# refl, apply and exact each close a Law, exact by converting a premise to the
# goal once, and every one of them was closed by
# the evidence the author wrote rather than by the compiler's own strategy.
grep -Eq "^Laws proven: +5$" "$report"
grep -Eq "^ +by a written proof: +5$" "$report"
grep -Eq "^Unresolved obligations: +0$" "$report"
grep -Eq "^Laws trusted: +0$" "$report"
grep -Eq "^Trusted external axioms: +0$" "$report"

output=$("$binary")
if [ "$output" != "41" ]; then
    echo "expected the verified program to print 41, got '$output'" >&2
    exit 1
fi

# The same unit, under each target standard the compiler supports.
for standard in c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/written_proof.cpp" -o "$run/written_proof_$standard" \
        --cppl-trust-report > "$run/report_$standard"
    grep -Eq "^ +by a written proof: +5$" "$run/report_$standard"
    # SPEC: SCOPE-001, SCOPE-002, SCOPE-003, VERIFIED-045. The proof
    # references disappear with their containing statements.
    "$CPPL" "-std=$standard" "$FIXTURES/evidence_scopes.cpp" -o "$run/scopes_$standard" \
        --cppl-trust-report > "$run/scopes_$standard.report"
    grep -Eq '^Proof declarations proven: +6$' "$run/scopes_$standard.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/scopes_$standard.report"
    grep -Eq '^Laws trusted: +0$' "$run/scopes_$standard.report"
    "$run/scopes_$standard"
    "$run/written_proof_$standard" > /dev/null
done

# SPEC: WORD-006. This becomes a keyword in C++20.
printf '%s\n' 'proof concept(unsigned x) proves (x == x) { refl; }' > "$run/pre20.cpp"
"$CPPL" -std=c++17 -fsyntax-only "$run/pre20.cpp" --cppl-trust-report > "$run/pre20.report"
grep -Eq '^Proof declarations proven: +1$' "$run/pre20.report"

echo "the written proofs are checked by the kernel, erased, and the program runs"
