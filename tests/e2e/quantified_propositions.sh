#!/usr/bin/env bash
# SPEC: FORALL-001. Check the quantified laws and their written proofs
# alongside the program's ordinary C++ identifiers.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/quantified-propositions.XXXXXX")
cat > "$run/endpoints.cpp" <<'CPP'
law lower(unsigned n)
    expects (forall (unsigned x) { x < 10u ==> x < n })
    proves (n >= 10u);
law upper(unsigned n)
    expects (forall (unsigned x) { 17u < x ==> n < x })
    proves (n <= 17u);
law signed_cut(int n)
    expects (forall (int x) { 30 > x ==> x < n })
    proves (n >= 30);
law wide_cut(unsigned long long n)
    expects (forall (unsigned long long x) { x < 18446744073709551615ull ==> x < n })
    proves (n == 18446744073709551615ull);
CPP
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" -fsyntax-only "$run/endpoints.cpp" --cppl-trust-report > "$run/endpoints-$standard.log"
    grep -Eq '^Laws proven: +4$' "$run/endpoints-$standard.log"
    grep -Eq '^  assumption-free: +4$' "$run/endpoints-$standard.log"

    "$CPPL" "-std=$standard" "$FIXTURES/quantified_propositions.cpp" -o "$run/$standard" \
        --cppl-trust-report > "$run/$standard.log"
    grep -Eq '^Laws proven: +18$' "$run/$standard.log"
    grep -Eq '^  by a written proof: +8$' "$run/$standard.log"
    grep -Eq '^Proof declarations proven: +5$' "$run/$standard.log"
    grep -Eq '^Function contracts proven: +4$' "$run/$standard.log"
    grep -Eq '^Laws trusted: +0$' "$run/$standard.log"
    grep -Eq '^Unresolved obligations: +0$' "$run/$standard.log"
    test "$("$run/$standard")" = '40 1 3 2'

    "$CPPL" "-std=$standard" "$FIXTURES/quantified_records.cpp" -o "$run/records-$standard" \
        --cppl-trust-report > "$run/records-$standard.log"
    grep -Eq '^Laws proven: +6$' "$run/records-$standard.log"
    grep -Eq '^  assumption-free: +6$' "$run/records-$standard.log"
    grep -Eq '^Function contracts proven: +1$' "$run/records-$standard.log"
    grep -Eq '^Unresolved obligations: +0$' "$run/records-$standard.log"
    "$run/records-$standard"
    if "$CPPL" "-std=$standard" "$FIXTURES/negative/quantified_records.cpp" -o "$run/false-$standard" \
        > "$run/false-$standard.log" 2>&1; then
        exit 1
    fi
    grep -Fq "law 'fabricated' is not proven" "$run/false-$standard.log"
    test ! -e "$run/false-$standard"
done
