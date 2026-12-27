#!/usr/bin/env bash
# SPEC: STDMODEL-001, STDMODEL-003, STDMODEL-004, STDMODEL-005, STDOBL-024,
# STDOBL-025, STDOBL-026, STDOBL-043, STDOBL-044, TUBOUND-014, ERASE-003
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
# shellcheck source=../support/libcxx.sh
source "$(dirname "$0")/../support/libcxx.sh"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/standard_library.XXXXXX")
report="$run/report"

check() {
    grep -Eq -- "$1" "$report" || { echo "missing $1" >&2; cat "$report" >&2; exit 1; }
}

exercise() {
    local fixture=$1 standard=$2 count=$3 model
    shift 3
    "$CPPL" "-std=$standard" -ffp-contract=off --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" \
        "$FIXTURES/$fixture.cpp" -o "$run/verified" > "$report"
    check "^Function contracts proven: +$count$"
    check "^Library-model-dependent claims: +$count$"
    check '^Unresolved obligations: +0$'
    check '^Trusted external axioms: +0$'
    check '^Trusted solvers: +0$'
    for model in "$@"; do
        check "rests on the std::$model model"
    done
    "$run/verified"
    "$CLANG" "-std=$standard" -ffp-contract=off -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
}

exercise owner_transfers c++17 6 unique_ptr shared_ptr weak_ptr
for standard in c++17 c++20 c++23 c++26; do
    exercise owner_inputs "$standard" 5 unique_ptr
done
exercise array_algorithms c++17 3 count equal is_sorted lexicographical_compare
for standard in c++17 c++20 c++23 c++26; do
    exercise integer_transfers "$standard" 7 exchange swap
    check '^Assumption-free claims: +0$'
    check '^Call preconditions proven: +9$'
    grep -Fq 'std::exchange(local, 8u)' "$run/runtime.cpp"
    grep -Fq 'std::swap(a, b)' "$run/runtime.cpp"
    exercise integer_gcd "$standard" 4 gcd
    check '^Assumption-free claims: +0$'
    test "$(grep -c 'call-site precondition factors -> std::gcd' "$report")" = 5
    grep -Fq 'std::gcd(a, b)' "$run/runtime.cpp"
done
exercise library_predicates c++20 5 cmp_less in_range popcount bit_floor isunordered
for standard in c++23 c++26; do
    exercise bit_permutations "$standard" 4 rotl rotr byteswap bit_ceil
    exercise sum_comparisons "$standard" 7 optional expected variant isnan
    features=$(printf '#include <algorithm>\n' | "$CLANG" "-std=$standard" -x c++ -E -dM -)
    if grep -q '^#define __cpp_lib_ranges_contains ' <<< "$features" &&
        grep -q '^#define __cpp_lib_ranges_starts_ends_with ' <<< "$features"; then
        exercise array_algorithms "$standard" 5 ranges::count ranges::equal ranges::is_sorted ranges::lexicographical_compare \
            ranges::contains ranges::starts_with ranges::ends_with
    else
        exercise array_algorithms "$standard" 4 ranges::count ranges::equal ranges::is_sorted ranges::lexicographical_compare
    fi
done

# Check the actual release in the headers, then follow a dependency arising
# only in the implementation through the interface into another unit.
for standard in c++23 c++26; do
    binding=$(libcxx_binding "$CLANG" "-std=$standard" -stdlib=libc++)
    test -n "$binding"
    for fixture in library_predicates sum_comparisons owner_transfers array_algorithms integer_gcd; do
        "$CPPL" -stdlib=libc++ "-std=$standard" -ffp-contract=off -c "$FIXTURES/$fixture.cpp" -o "$run/$fixture.o" \
            --cppl-trust-report > "$report"
        grep -Fq "rests on the $binding" "$report"
        check '^Unresolved obligations: +0$'
    done
done
binding=$(libcxx_binding "$CLANG" -std=c++20 -stdlib=libc++)
test -n "$binding"
"$CPPL" -stdlib=libc++ -std=c++20 -c "$FIXTURES/cross_tu/sequences.cpp" -o "$run/provider.o" \
    "--cppl-emit-interface=$run/provider.cppli"
"$CPPL" -stdlib=libc++ -std=c++20 -c "$FIXTURES/cross_tu/sequences_middle.cpp" -o "$run/client.o" \
    "--cppl-import-interface=$run/provider.cppli" --cppl-trust-report > "$report"
grep -Fq "whose proof rests on the $binding" "$report"
grep -Fq 'whose proof rests on the std::vector model' "$report"

# SPEC: STDMODEL-018, TUBOUND-014. A client sees only the contract.
printf '%s\n' 'verified unsigned factors() ensures (result == 6u);' \
    'verified unsigned factored_client() ensures (result == 6u) { return factors(); }' > "$run/client.cpp"
"$CPPL" -std=c++23 -c "$FIXTURES/integer_gcd.cpp" -o "$run/gcd.o" \
    "--cppl-emit-interface=$run/gcd.cppli"
"$CPPL" -std=c++23 -c "$run/client.cpp" -o "$run/client.o" \
    "--cppl-import-interface=$run/gcd.cppli" --cppl-trust-report > "$report"
check '^Function contracts proven: +1$'
check '^Assumption-free claims: +0$'
grep -Fq 'whose proof rests on the std::gcd model' "$report"

printf '%s\n' 'verified unsigned before_exchange() ensures (result == 3u);
verified int read_both() ensures (result == 1);
verified unsigned first_client() ensures (result == 3u) { return before_exchange(); }
verified int second_client() ensures (result == 1) { return read_both(); }' > "$run/client.cpp"
"$CPPL" -std=c++23 -c "$FIXTURES/integer_transfers.cpp" -o "$run/transfer.o" \
    "--cppl-emit-interface=$run/transfer.cppli"
"$CPPL" -std=c++23 -c "$run/client.cpp" -o "$run/client.o" \
    "--cppl-import-interface=$run/transfer.cppli" --cppl-trust-report > "$report"
check '^Function contracts proven: +2$'
check '^Assumption-free claims: +0$'
grep -Fq 'whose proof rests on the std::exchange model' "$report"
grep -Fq 'whose proof rests on the std::swap model' "$report"
