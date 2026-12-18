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

exercise owner_transfers c++17 5 unique_ptr shared_ptr weak_ptr
exercise array_algorithms c++17 3 count equal is_sorted lexicographical_compare
exercise library_predicates c++20 5 cmp_less in_range popcount bit_floor isunordered
exercise sum_comparisons c++23 6 optional expected variant isnan
features=$(printf '#include <algorithm>\n' | "$CLANG" -std=c++23 -x c++ -E -dM -)
if grep -q '^#define __cpp_lib_ranges_contains ' <<< "$features" &&
    grep -q '^#define __cpp_lib_ranges_starts_ends_with ' <<< "$features"; then
    exercise array_algorithms c++23 5 ranges::count ranges::equal ranges::is_sorted ranges::lexicographical_compare \
        ranges::contains ranges::starts_with ranges::ends_with
else
    exercise array_algorithms c++23 4 ranges::count ranges::equal ranges::is_sorted ranges::lexicographical_compare
fi

# Check the actual release in the headers, then follow a dependency arising
# only in the implementation through the interface into another unit.
binding=$(libcxx_binding "$CLANG" -std=c++23 -stdlib=libc++)
test -n "$binding"
for fixture in library_predicates sum_comparisons owner_transfers array_algorithms; do
    "$CPPL" -stdlib=libc++ -std=c++23 -ffp-contract=off -c "$FIXTURES/$fixture.cpp" -o "$run/$fixture.o" \
        --cppl-trust-report > "$report"
    grep -Fq "rests on the $binding" "$report"
    check '^Unresolved obligations: +0$'
done
"$CPPL" -stdlib=libc++ -std=c++20 -c "$FIXTURES/cross_tu/sequences.cpp" -o "$run/provider.o" \
    "--cppl-emit-interface=$run/provider.cppli"
"$CPPL" -stdlib=libc++ -std=c++20 -c "$FIXTURES/cross_tu/sequences_middle.cpp" -o "$run/client.o" \
    "--cppl-import-interface=$run/provider.cppli" --cppl-trust-report > "$report"
grep -Fq "whose proof rests on the $binding" "$report"
grep -Fq 'whose proof rests on the std::vector model' "$report"
