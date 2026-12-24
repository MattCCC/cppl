#!/usr/bin/env bash
# What operations of std::optional, std::variant and std::expected cannot let
# through (SPEC.md Annex J.3-J.5, STDMODEL-003, STDMODEL-004, STDMODEL-005).
#
# A payload is read only in its state, which the path must establish where the
# read stands; a write establishes a new version, so nothing known of the
# payload before it describes the value after it, whether the write is direct,
# through a reference, in a loop or in a callee. A form whose value the model
# does not state is refused where it is written. Each program here is one step
# past that boundary and must be refused for that reason; the accepted twins are
# in fixtures/sum_type_operations.cpp and fixtures/expected_operations.cpp,
# driven by e2e/sum_type_operations.sh.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/sum-type-operations.XXXXXX")

refuse() {
    local name="$1"
    shift
    local status=0
    "$CPPL" -std=c++23 -ffp-contract=off --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic
    for diagnostic in "$@"; do
        if ! grep -qF "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

owed() {
    echo "error [kernel-rejection]: call-site precondition for '$1 -> $2' is not proven"
}

# SPEC: STDMODEL-003, DEFINEDBEHAVIOR-027, STDOBL-019, COVERAGE-083
# A payload read owes its state: with nothing establishing it, after `reset()`
# replaced it, and after a write through a reference, in a loop or in a callee.
refuse sum_payload_unknown_state "sum_payload_unknown_state.cpp:9:12: $(owed engaged_parameter 'std::optional::operator*')"
refuse sum_payload_after_reset "sum_payload_after_reset.cpp:12:12: $(owed rewritten 'std::optional::value')"
refuse sum_alias_write "sum_alias_write.cpp:12:12: $(owed through_reference 'std::optional::operator*')"
refuse sum_loop_write "sum_loop_write.cpp:18:12: $(owed looped 'std::optional::operator*')"
refuse sum_call_write "sum_call_write.cpp:18:12: $(owed filled 'std::optional::operator*')"

# SPEC: STDMODEL-003
# The payload a write establishes replaces the one before it, and the value a
# reference parameter is left with is the last write's.
refuse sum_stale_payload "error [kernel-rejection]: return path 'rewritten path 1' does not satisfy its contract"
refuse sum_post_state "error [kernel-rejection]: return path 'fill path 1' does not satisfy its contract"

# SPEC: STDMODEL-004, DEFINEDBEHAVIOR-018, STDOBL-020, COVERAGE-084
refuse sum_wrong_alternative "sum_wrong_alternative.cpp:11:12: $(owed switched 'std::variant::get')"

# SPEC: STDMODEL-005, STDOBL-021, COVERAGE-085
refuse sum_error_of_value "sum_error_of_value.cpp:10:12: $(owed failed 'std::expected::error')"
refuse sum_value_of_error "sum_value_of_error.cpp:11:12: $(owed replaced 'std::expected::value')"

# SPEC: STDMODEL-003, SPECEXPR-002, ARITH-010
# A clause reads a payload only where it shows the state that holds it: not
# where nothing does, not under the outcome of `||` that rules it out, and not
# where the state it shows is another path's. A wrong member is not the one the
# payload's summary states. A write is a statement of its own.
refuse sum_payload_in_clause_unguarded "error [kernel-rejection]: return path 'engaged_parameter path 2' does not satisfy its contract"
refuse optional_payload_unguarded \
    "optional_payload_unguarded.cpp:19:9: error [kernel-rejection]: return path 'at_level path 1' does not satisfy its contract" \
    "optional_payload_unguarded.cpp:19:9: error [kernel-rejection]: return path 'at_level path 2' does not satisfy its contract"
refuse optional_payload_after_nullopt "optional_payload_after_nullopt.cpp:19:23: $(owed emptied 'std::optional::operator*')" \
    "error [kernel-rejection]: return path 'cleared path 1' does not satisfy its contract"
refuse optional_payload_wrong_member \
    "error [kernel-rejection]: return path 'at_level path 3' does not satisfy its contract"
# SPEC: STDMODEL-003, ARITH-008
# A payload converted from a wider integer owes that the value fits.
refuse optional_payload_narrowed \
    "optional_payload_narrowed.cpp:11:12: error [kernel-rejection]: an operation in verified function 'narrowed' is not shown to have defined behavior: unrepresentable conversion: 'a#0' of type 'long long' is not shown to be a value of 'int'"
# SPEC: STDMODEL-003, ARITH-011
# A pure body's read is no definition's, and owes its state as a body's does.
refuse optional_payload_in_definition "optional_payload_in_definition.cpp:12:12: $(owed payload 'std::optional::operator*')"
# SPEC: STDMODEL-003, R.6
# Two reference parameters written with payloads may be one object.
refuse optional_payload_aliased_outputs \
    "optional_payload_aliased_outputs.cpp:36:5: error [kernel-rejection]: return path 'matched path 1' does not satisfy its contract"
# SPEC: STDMODEL-003, STDMODEL-004, STDMODEL-005, DEFINEDBEHAVIOR-014
# A write reads what it is given after it destroyed the payload held.
gone() {
    echo "verified function '$1' has a body this implementation cannot state as a value: '$2' destroys the payload held before it constructs the new one from its argument"
}
refuse sum_destroyed_operands \
    "$(gone emplaced std::optional::emplace)" \
    "$(gone emplaced_members std::optional::emplace)" \
    "$(gone emplaced_largest std::optional::emplace)" \
    "$(gone switched std::variant::emplace)" \
    "$(gone assigned 'std::variant::operator=')" \
    "$(gone recovered 'std::expected::operator=')" \
    "$(gone through_reference std::optional::emplace)"
# SPEC: STDMODEL-003, STDMODEL-005, ARITH-008
# An error is the one the std::unexpected holds, converted to its type, and a
# comparison a program declares for a payload is not the payload's own.
refuse sum_false_values \
    "'narrowed path 1' does not satisfy its contract" \
    "'compared path 1' does not satisfy its contract" \
    "'std::optional::operator!=' compares a payload of type 'Shade'" \
    "'std::variant::operator!=' compares a payload of type 'Shade'" \
    "'std::optional::operator==' compares a payload of type 'Box<int>::Kind'"
refuse sum_write_as_value "'std::optional::emplace' is modeled only as a statement of its own"

# SPEC: STDMODEL-003, STDMODEL-004, EDGECASE-012
# Forms whose value the model does not state.
refuse sum_unmodeled_forms \
    "an operation in verified function 'converted' is not shown to have defined behavior" \
    "verified function 'written_through' has a body this implementation cannot state as a value: only a local variable is assigned" \
    "'std::optional::operator*' reads a payload of type 'Counted', which is not modeled: the copy constructor of 'Counted' is user-provided" \
    "the postcondition of verified function 'measured' is not modeled by this implementation: 'std::optional::operator*' reads a payload of type 'Measured', which is not modeled: only a scalar, or a struct whose members are all such payloads, is" \
    "verified function 'paired' has a body this implementation cannot state as a value: local 'p.text' has type 'const char *', which is not modeled" \
    "error [proof-failure]: verified function 'wrong_qualification' does not satisfy its contract" \
    "$(owed different_qualification 'std::variant::get')" \
    "$(owed repeated 'std::variant::get')" \
    "$(owed repeated_stale 'std::variant::get')" \
    "return path 'repeated_clause path 1' does not satisfy its contract"

# SPEC: STDMODEL-003, STDMODEL-004, CLASS-020
# Replacing the payload held destroys it, and a destructor the program provides
# has effects the summary does not state.
destroys() {
    echo "'$1' destroys the payload held, and destroying '$2' runs a destructor whose effects are not modeled there"
}
refuse sum_payload_destroyed \
    "verified function 'reset' has a body this implementation cannot state as a value: $(destroys std::optional::reset Guard)" \
    "verified function 'emptied' has a body this implementation cannot state as a value: $(destroys 'std::optional::operator=' Pair)" \
    "verified function 'assigned' has a body this implementation cannot state as a value: $(destroys 'std::optional::operator=' Guard)" \
    "verified function 'swapped' has a body this implementation cannot state as a value: $(destroys std::optional::swap Guard)" \
    "verified function 'switched' has a body this implementation cannot state as a value: $(destroys 'std::variant::operator=' Guard)" \
    "verified function 'emplaced' has a body this implementation cannot state as a value: $(destroys std::variant::emplace Guard)"

echo 'std::optional, std::variant and std::expected operations refused past their boundaries'
