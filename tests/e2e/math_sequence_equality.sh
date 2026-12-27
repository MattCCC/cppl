#!/usr/bin/env bash
# SPEC: SCHEMA-060 CXXTYPE-016
# Two sequences of equal sizes with equal reads at every index below both sizes
# are equal, over any element type: the premise names no element. The reader
# checks both premises (`Relations::extensional`), `cppl-recheck` checks them
# again, and without one of them the equality stays unproven.
set -euo pipefail
cppl=$1
fixtures=$2
recheck=$5
mkdir -p "$3"
work=$(mktemp -d "$3/sequence-equality.XXXXXXXX")

# Every claim is proven, none assumed, and the evidence is the same under each
# language standard.
for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only "$fixtures/math_sequence_equality.cpp" --cppl-emit-evidence="$work/$std.ev"
    "$recheck" "$work/$std.ev" > "$work/$std.report"
    grep -Eq '([0-9]+) proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of \1 obligations,' \
        "$work/$std.report"
done
cmp "$work/c++17.ev" "$work/c++20.ev"
cmp "$work/c++20.ev" "$work/c++23.ev"

# The premise of `same_reads` as the reader gets it: both bounds, and each read
# with its own bound as witness. Evidence in which the reads are those of one
# sequence, or have each other's bound as witness, or in which the sizes are
# those of one sequence, is no evidence.
evidence=$work/c++20.ev
reads='(imp 0 (and 0 (lt 0 (ref 3) (size 0 (ref 1))) (lt 0 (ref 3) (size 0 (ref 2)))) (eq 0 (at 0 (ref 1) (ref 3) (guard_witness 0)) (at 0 (ref 2) (ref 3) (guard_witness 1))))'
grep -Fq "$reads" "$evidence"
# changed NAME FROM TO: the evidence with FROM replaced by TO is refused.
changed() {
    local text
    text=$(< "$evidence")
    [[ $text == *"$2"* ]]
    printf '%s\n' "${text/"$2"/"$3"}" > "$work/$1.ev"
    if "$recheck" "$work/$1.ev" > "$work/$1.report" 2>&1; then
        echo "changed evidence was accepted: $1" >&2
        exit 1
    fi
}
changed own-reads "(at 0 (ref 2) (ref 3) (guard_witness 1))" "(at 0 (ref 1) (ref 3) (guard_witness 0))"
changed crossed "(guard_witness 0)) (at 0 (ref 2)" "(guard_witness 1)) (at 0 (ref 2)"
changed own-size "(eq 0 (size 0 (ref 1)) (size 0 (ref 2)))" "(eq 0 (size 0 (ref 1)) (size 0 (ref 1)))"
changed nonempty "(eq 0 (nat_lit 0) (size 0 (ref 2)))" "(eq 0 (nat_lit 1) (size 0 (ref 2)))"

# refuse NAME: the false claim NAME has no proof, under every standard, with
# that one error, and writes no evidence.
refuse() {
    local name=$1 std
    for std in c++17 c++20 c++23; do
        if "$cppl" -std=$std -fsyntax-only "$fixtures/negative/math_sequence_equality/$name.cpp" \
            --cppl-emit-evidence="$work/$name.ev" 2> "$work/$name.err"; then
            echo "$name was accepted under $std" >&2
            exit 1
        fi
        grep -Fq "error [kernel-rejection]: mathematical declaration '$name': typed Law is not proven" "$work/$name.err" ||
            { cat "$work/$name.err" >&2; exit 1; }
        [ "$(grep -c 'error' "$work/$name.err")" = 1 ] || { cat "$work/$name.err" >&2; exit 1; }
        test ! -e "$work/$name.ev"
    done
}

# The sizes are not equal, or are those of another sequence.
refuse false_sizes
refuse false_ordered_sizes
refuse false_other_sizes
refuse false_empty
refuse false_left_empty
refuse false_right_empty
refuse false_singletons
refuse false_unit_vectors
# The reads are not stated, or are those of another sequence, at one index,
# under a further condition, beside another case, of images or of some index.
refuse false_reads
refuse false_other_reads
refuse false_own_reads
refuse false_ordered_reads
refuse false_one_index
refuse false_condition
refuse false_choice
refuse false_image
refuse false_index
