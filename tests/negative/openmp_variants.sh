#!/usr/bin/env bash
# SPEC: DECLCOVER-021, EXPR-022, SRCCOMPAT-001
#
# OpenMP lets a call reach a variant of the function it names. A unit that
# declares one is refused wherever Clang has OpenMP on, however the variant is
# written, and verified where the directive means nothing.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/openmp-variants.XXXXXX")

# refused <fixture> <line> <the variant as written>: both options that turn
# OpenMP on refuse the unit at the line, name the variant and the rule, and
# leave no program.
refused() {
    local file="$1" line="$2" written="$3" option standard status log
    for option in -fopenmp -fopenmp-simd; do
        for standard in c++17 c++26; do
            status=0
            log="$run/$(basename "$file")$option-$standard.log"
            "$CPPL" "-std=$standard" "$option" "$FIXTURES/$file.cpp" -o "$run/refused" > "$log" 2>&1 || status=$?
            if [ "$status" -ne 1 ] || [ -e "$run/refused" ] ||
                [ "$(grep -c 'error \[' "$log")" -ne 1 ] ||
                ! grep -F "$file.cpp:$line:1: error [unsupported-semantics]: " "$log" |
                    { grep -F "by '$written'" | grep -F "(SPEC.md DECLCOVER-021)"; } > /dev/null; then
                echo "$file was not refused for its variant under $option in $standard: status $status" >&2
                cat "$log" >&2
                exit 1
            fi
        done
    done
}

# accepted <program> <option>...: the unit verifies and its program returns 0.
accepted() {
    local program="$run/$1" standard
    shift
    for standard in c++17 c++20 c++23 c++26; do
        if ! "$CPPL" "-std=$standard" "$@" "$FIXTURES/openmp_variants.cpp" -o "$program" > "$program.log" 2>&1; then
            echo "openmp_variants was refused with '$*' in $standard" >&2
            cat "$program.log" >&2
            exit 1
        fi
        "$program"
    done
}

variant='declare variant(other) match(implementation = {vendor(llvm)})'
refused negative/openmp_variants/declared 9 "#pragma omp $variant"
refused negative/openmp_variants/region 11 '#pragma omp begin declare variant match(implementation = {vendor(llvm)})'
refused negative/openmp_variants/pragma_operator 11 "#pragma omp $variant"
refused negative/openmp_variants/attribute 8 "[[omp::directive($variant)]]"
refused negative/openmp_variants/attribute_in_digraphs 8 "<:<:using omp: directive($variant):>:>"
refused openmp_variants 12 "#pragma omp $variant"

accepted ignored
accepted other-directives -fopenmp-simd -DWITHOUT_VARIANT

echo "a call OpenMP may replace is refused, however the variant is written: ok"
