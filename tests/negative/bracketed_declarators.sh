#!/usr/bin/env bash
# SPEC: WORD-015, CLASS-004, LAW-005, LOOP-001, TEMPLATE-001, STDMODEL-020,
# TERMINATION-004, PROOFSRC-005
#
# A declaration is read past what its brackets hold: the arguments of a template
# in a return type, in an explicit specialization or in the base of a class,
# attributes, `decltype`, the condition of `explicit`, and parentheses around the
# name alone. An explicit instantiation may leave its template arguments to be
# deduced, and a comma between template arguments separates neither two measures
# nor two terms of a proof.
#
# Reading such a declaration is no reason to believe it. Each accepted fixture is
# proven by evidence the kernel checks again, and each form has a counterpart in
# `negative/` with a contract, an invariant, a measure or an argument that is
# false, refused where it stands.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bracketed-declarators.XXXXXX")

accept() {
    local name="$1" standard output
    for standard in c++17 c++20 c++23 c++26; do
        output="$run/$name-$standard"
        if ! "$CPPL" "-std=$standard" "$FIXTURES/$name.cpp" "--cppl-emit-evidence=$output.ev" -o "$output" \
            > "$output.log" 2>&1; then
            echo "$name was refused in $standard" >&2
            cat "$output.log" >&2
            exit 1
        fi
        "$RECHECK" "$output.ev" > "$output.recheck"
        grep -Eq ' 0 trusted, 0 rejected of [1-9][0-9]* obligations' "$output.recheck"
        "$output"
    done
}

# refuse <fixture> <place> <reason>...: the fixture is refused in the first and
# the last standard with an error for the reason at each place and nowhere else,
# and produces no program.
refuse() {
    local fixture="$1" file standard status log stated
    file=$(basename "$fixture").cpp
    shift
    for standard in c++17 c++26; do
        status=0
        stated=0
        log="$run/$(basename "$fixture")-$standard.log"
        "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/negative/$fixture.cpp" -o "$run/refused" \
            > "$log" 2>&1 || status=$?
        if [ "$status" -ne 1 ] || [ -e "$run/refused" ]; then
            echo "$fixture was not refused in $standard: status $status" >&2
            cat "$log" >&2
            exit 1
        fi
        for ((at = 1; at < $#; at += 2)); do
            if ! grep -F "$file:${!at}: error [" "$log" | grep -qF -- "${*:at+1:1}"; then
                echo "$fixture was not refused at ${!at} in $standard: ${*:at+1:1}" >&2
                cat "$log" >&2
                exit 1
            fi
            stated=$((stated + 1))
        done
        if [ "$(grep -c ': error \[' "$log")" -ne "$stated" ]; then
            echo "$fixture reported other errors than the $stated stated in $standard" >&2
            cat "$log" >&2
            exit 1
        fi
    done
}

unkept="does not satisfy its contract"

accept bracketed_declarators
refuse bracketed_declarators/return_types \
    20:12 "'parenthesized' $unkept" 26:12 "'called' $unkept" 32:12 "'braced' $unkept" 38:12 "'cast' $unkept" \
    44:12 "'compared' $unkept" 50:12 "'declared' $unkept" 56:12 "'trailing' $unkept"
refuse bracketed_declarators/specializations \
    14:12 "'chosen' $unkept" 21:12 "'chosen' $unkept" 28:12 "'chosen' $unkept" \
    42:12 "'as_the_template_states' $unkept"
refuse bracketed_declarators/names \
    9:12 "'enclosed' $unkept" 15:12 "'enclosed_twice' $unkept" 21:12 "'of_a_named_type' $unkept" \
    27:12 "'marked' $unkept" 37:6 "'Held::Held path 1' $unkept"
refuse bracketed_declarators/scopes \
    8:12 "'old::inside' $unkept" 11:5 "law 'one_value' is not proven" \
    19:21 "this value is not shown to satisfy refinement type 'Positive'" 28:12 "'shown::inside' $unkept" \
    38:9 "'Aligned::get path 1' $unkept" 48:9 "'Attributed::get path 1' $unkept" \
    58:9 "'Replaced::get path 1' $unkept" 71:9 "'Derived::get path 1' $unkept"
refuse bracketed_declarators/loop_keyword 7:20 "loop invariant 'waits loop at line 6 invariant 1' does not hold on entry"

accept function_instantiations
refuse function_instantiations/false_contracts \
    10:27 "'deduced path 1' $unkept" 19:27 "'empty_list path 1' $unkept" 28:27 "'parenthesized path 1' $unkept" \
    45:12 "'overloaded' $unkept" 56:27 "'numbers::qualified path 1' $unkept" 63:12 "'numbers::bracketed' $unkept" \
    76:16 "'Kept::held' $unkept" 88:16 "'Counted::reached path 1' $unkept"
refuse function_instantiations/false_at_one_argument \
    8:27 "'true_first' $unkept" 18:27 "'false_first' $unkept" 28:27 "'beside_a_call' $unkept" \
    38:31 "'Kept::held' $unkept"
refined() {
    printf '%s' "refinement 'Positive' is written as a template argument of '$1', whose instantiation holds it as its base type"
}
refuse function_instantiations/refined_arguments \
    44:19 "$(refined plain)" 45:19 "$(refined parenthesized)" 46:15 "$(refined overloaded)" \
    47:19 "$(refined overloaded)" 48:30 "$(refined numbers::qualified)"

accept template_argument_commas
refuse template_argument_commas/measures \
    12:20 "loop measure 'grows loop at line 10 measure' is not shown to decrease on every iteration" \
    28:20 "loop measure 'restarts loop at line 26 measure' is not shown to decrease on every iteration" \
    47:12 "recursive call 'stays -> stays' is not shown to be made at a smaller measure"
refuse template_argument_commas/proof_terms \
    13:5 "'ordered' establishes the goal only under premises not proven here" \
    19:5 "'ordered' does not prove what proof 'four_and_four' claims"

echo 'declarations are read past what their brackets hold, and checked'
