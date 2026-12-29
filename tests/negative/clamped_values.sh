#!/usr/bin/env bash
# What `std::clamp` in a verified body cannot let through (SPEC.md STDOBL-043,
# STDMODEL-010; TRUST.md TCB-LIB-015).
#
# `clamped_values_false_claims` holds the twins of `fixtures/clamped_values.cpp`
# (driven by `e2e/clamped_values.sh`): bounds not shown ordered, whose
# precondition is refused where the call is evaluated, a value below the range
# claimed kept, the lower bound claimed passed, and a value past the upper
# bound claimed to be the lower one, each rejected by the kernel.
# `clamped_values_refusals` holds the forms still refused: a clamp with a
# comparison, one over `bool`, one over `char32_t`, one in a contract clause,
# a reference bound to a clamp's result, and a clamp whose argument calls
# `std::max` with a comparison, which is not modeled. `clamped_values_lookalike` holds a
# function template named `clamp` in a namespace `std` nested in another
# namespace, inside a linkage block, which is not the library's and is called
# as an unverified function; `clamped_values_system_lookalike` holds one a
# system header declares, which only its namespace tells from the library's. Every error is pinned: a unit refused for more
# reasons than its cases state is refused for a reason no case checks.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(cd "$(mktemp -d "$WORK/clamped_values.XXXXXX")" && pwd)

refuse() {
    local standard="$1"
    local name="$2"
    shift 2
    local status=0
    (cd "$FIXTURES" && "$CPPL" "-std=$standard" --cppl-trust-report "$name.cpp" -o "$run/$name") \
        > "$run/$name.log" 2>&1 || status=$?

    if [ "$status" -ne 1 ]; then
        echo "$name ended with status $status in $standard, not a refusal" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name in $standard" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven in $standard" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic errors=0
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail in $standard for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
        case "$diagnostic" in
        *'error ['*) errors=$((errors + 1)) ;;
        esac
    done
    if [ "$(grep -c 'error \[' "$run/$name.log")" -ne "$errors" ]; then
        echo "$name was refused in $standard for more reasons than its cases state" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    # SPEC: STDOBL-043
    refuse "$standard" clamped_values_false_claims \
        "clamped_values_false_claims.cpp:10:12: error [kernel-rejection]: call-site precondition for 'unordered -> std::clamp' is not proven" \
        "clamped_values_false_claims.cpp:17:12: error [kernel-rejection]: return path 'kept path 1' does not satisfy its contract" \
        "clamped_values_false_claims.cpp:24:12: error [kernel-rejection]: return path 'above_low path 1' does not satisfy its contract" \
        "clamped_values_false_claims.cpp:31:12: error [kernel-rejection]: return path 'swapped path 1' does not satisfy its contract"

    # SPEC: STDOBL-043
    refuse "$standard" clamped_values_refusals \
        "clamped_values_refusals.cpp:6:14: error [unsupported-semantics]: verified function 'compared' has a body this implementation cannot state as a value: it uses 'std::clamp' at line 9, a standard algorithm (SPEC.md STDOBL-043), which this implementation does not model" \
        "clamped_values_refusals.cpp:13:15: error [unsupported-semantics]: verified function 'flag' has a body this implementation cannot state as a value: it uses 'std::clamp' at line 16, a standard algorithm (SPEC.md STDOBL-043), which this implementation does not model" \
        "clamped_values_refusals.cpp:22:24: error [unsupported-semantics]: the postcondition of verified function 'in_clause' is not modeled by this implementation: 'std::clamp' owes '!(hi < lo)' where it is evaluated, which a contract clause is not; state the bounds it needs instead (SPEC.md STDOBL-043)" \
        "clamped_values_refusals.cpp:29:19: error [unsupported-semantics]: verified function 'letter' has a body this implementation cannot state as a value: it uses 'std::clamp' at line 32, a standard algorithm (SPEC.md STDOBL-043), which this implementation does not model" \
        "clamped_values_refusals.cpp:37:14: error [unsupported-semantics]: verified function 'kept' has a body this implementation cannot state as a value: reference 'within' must bind a tracked local object; this reference binding is not modeled" \
        "clamped_values_refusals.cpp:46:14: error [unsupported-semantics]: verified function 'raised' has a body this implementation cannot state as a value: it uses 'std::max' at line 49, a standard algorithm (SPEC.md STDOBL-043), which this implementation does not model"

    # SPEC: STDMODEL-010
    refuse "$standard" clamped_values_lookalike \
        "clamped_values_lookalike.cpp:17:14: error [unsupported-semantics]: verified function 'lookalike' has a body this implementation cannot state as a value: it calls a function that is not declared pure, so its value is not a mathematical function of its arguments: 'shadow::std::clamp'"

    # SPEC: STDOBL-043, STDMODEL-010
    # The same name in a system header, where only the namespace tells it
    # from the library's.
    refuse "$standard" clamped_values_system_lookalike \
        "clamped_values_system_lookalike.cpp:7:14: error [unsupported-semantics]: verified function 'lookalike' has a body this implementation cannot state as a value: it calls a function that is not declared pure, so its value is not a mathematical function of its arguments: 'vendor::std::clamp'"
done

echo 'std::clamp is refused where its bounds are not shown ordered, past what it establishes, and in every form it does not model'
