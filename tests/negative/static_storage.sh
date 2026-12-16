#!/usr/bin/env bash
# What a variable of static or thread storage in a verified body cannot let
# through (SPEC.md E.19, E.20, CONCUR-002, X.106 CONSTRUCT-106, X.107
# CONSTRUCT-107, X.108 CONSTRUCT-108).
#
# `static_storage_false_claims` makes, for each function of
# `fixtures/static_storage.cpp` (driven by `e2e/static_storage.sh`), one claim
# that a constant of static storage or a thread-local local holds another
# value than C++ gives it, and each is refused at its own line.
# `static_storage_refusals` uses, one function each, every variable of static
# or thread storage this implementation does not model, and each is refused by
# name: a static local that is not a constant, one `const` whose initializer
# is neither `constexpr` nor a literal, one of class type, one a lambda's body
# declares, and a namespace-scope variable read, written or incremented,
# thread-local or not; and a `thread_local` local beside a call or a value of
# class type, with its address taken or a reference, `const` or not, bound to
# it or to the assignment that writes it, with a computed initializer, of
# class, `volatile` or refined type, in a lambda's body, reached by a `switch`
# past its declaration, or in a `pure` function, verified or not. Every error
# is pinned: a unit refused for more reasons than its cases state is refused
# for a reason no case checks.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(cd "$(mktemp -d "$WORK/static_storage.XXXXXX")" && pwd)

refuse() {
    local name="$1"
    shift
    local status=0
    (cd "$FIXTURES" && "$CPPL" "-std=${STANDARD:-c++20}" --cppl-trust-report "$name.cpp" -o "$run/$name") \
        > "$run/$name.log" 2>&1 || status=$?

    if [ "$status" -ne 1 ]; then
        echo "$name ended with status $status, not a refusal" >&2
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
    local diagnostic errors=0
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
        case "$diagnostic" in
        *'error ['*) errors=$((errors + 1)) ;;
        esac
    done
    if [ "$(grep -c 'error \[' "$run/$name.log")" -ne "$errors" ]; then
        echo "$name was refused for more reasons than its cases state" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# SPEC: CONSTRUCT-106, CONSTRUCT-107, CONSTRUCT-108
# A factor, a mode, a limit, a lambda's step, a loop's step and a shift, each
# claimed to be another constant than the one declared; a thread-local
# counter claimed to step by two, a halved value claimed to start from its
# initializer, a mode claimed still off and a count claimed to rise.
refuse static_storage_false_claims \
    "static_storage_false_claims.cpp:15:12: error [proof-failure]: verified function 'scaled' does not satisfy its contract" \
    "static_storage_false_claims.cpp:15:12: note: counterexample: the goal is false when x = 1" \
    "static_storage_false_claims.cpp:23:12: error [proof-failure]: verified function 'enabled' does not satisfy its contract" \
    "static_storage_false_claims.cpp:23:12: note: counterexample: the goal is false" \
    "static_storage_false_claims.cpp:31:12: error [proof-failure]: verified function 'limited' does not satisfy its contract" \
    "static_storage_false_claims.cpp:31:12: note: counterexample: the goal is false when x = 9" \
    "static_storage_false_claims.cpp:43:12: error [kernel-rejection]: return path 'stepped path 1' does not satisfy its contract" \
    "static_storage_false_claims.cpp:43:12: note: counterexample: the goal is false when x = 0" \
    "static_storage_false_claims.cpp:53:5: error [kernel-rejection]: loop invariant 'summed loop at line 53 invariant 2' is not preserved by an iteration" \
    "static_storage_false_claims.cpp:61:12: error [kernel-rejection]: return path 'summed path 1' does not satisfy its contract" \
    "static_storage_false_claims.cpp:70:12: error [kernel-rejection]: return path 'shifted path 1' does not satisfy its contract" \
    "static_storage_false_claims.cpp:70:12: note: counterexample: the goal is false when x = 0" \
    "static_storage_false_claims.cpp:80:12: error [kernel-rejection]: return path 'counted path 1' does not satisfy its contract" \
    "static_storage_false_claims.cpp:89:12: error [kernel-rejection]: return path 'halved path 1' does not satisfy its contract" \
    "static_storage_false_claims.cpp:89:12: note: counterexample: the goal is false when last at line 87 = 0" \
    "static_storage_false_claims.cpp:98:12: error [kernel-rejection]: return path 'switched_on path 1' does not satisfy its contract" \
    "static_storage_false_claims.cpp:98:12: note: counterexample: the goal is false when mode at line 96 = 0" \
    "static_storage_false_claims.cpp:116:12: error [kernel-rejection]: return path 'counted_down path 1' does not satisfy its contract"

# SPEC: CONSTRUCT-106, CONSTRUCT-107, CONSTRUCT-108, E.19, E.20, CONCUR-002
refuse static_storage_refusals \
    "static_storage_refusals.cpp:169:15: error [unsupported-semantics]: pure function 'remembered' cannot be established pure: it declares thread-local 'last'" \
    "static_storage_refusals.cpp:175:24: error [unsupported-semantics]: pure function 'recalled' cannot be established pure: it declares thread-local 'last'" \
    "static_storage_refusals.cpp:14:19: error [unsupported-semantics]: verified function 'mutable_static' has a body this implementation cannot state as a value: local 'calls' has static storage and is not a constant: it keeps its value from one call to the next, and any code with access to it, another thread's included, may change it, so no value read from it is stable without a thread model, which is not modeled (SPEC.md E.19, CONCUR-002, CONSTRUCT-106)" \
    "static_storage_refusals.cpp:24:19: error [unsupported-semantics]: verified function 'const_static' has a body this implementation cannot state as a value: local 'three' has static storage and an initializer that is neither 'constexpr' nor a literal, so C++ does not check that it is a constant expression, and code may run where it is declared; declare it 'constexpr' (SPEC.md CONSTRUCT-106)" \
    "static_storage_refusals.cpp:33:14: error [unsupported-semantics]: verified function 'class_static' has a body this implementation cannot state as a value: local 'pair' has static storage and type 'const Pair'; a constant of static storage is modeled for an integer, a floating value, 'bool' or an enumeration only (SPEC.md CONSTRUCT-106)" \
    "static_storage_refusals.cpp:47:19: error [unsupported-semantics]: verified function 'called_beside' has a body this implementation cannot state as a value: thread-local 'calls' is declared in a body that makes a call, which could run this function again before it returns and change the instance; a thread-local variable is modeled only in a body that runs no code but its own (SPEC.md E.20, CONCUR-002, CONSTRUCT-107)" \
    "static_storage_refusals.cpp:56:19: error [unsupported-semantics]: verified function 'address_taken' has a body this implementation cannot state as a value: thread-local 'calls' is named other than to read, assign or update its value: its address or a reference to it could reach another thread, which is not modeled (SPEC.md E.20, CONCUR-002, CONSTRUCT-107)" \
    "static_storage_refusals.cpp:66:19: error [unsupported-semantics]: verified function 'reference_bound' has a body this implementation cannot state as a value: thread-local 'calls' is named other than to read, assign or update its value: its address or a reference to it could reach another thread, which is not modeled (SPEC.md E.20, CONCUR-002, CONSTRUCT-107)" \
    "static_storage_refusals.cpp:76:19: error [unsupported-semantics]: verified function 'const_reference_bound' has a body this implementation cannot state as a value: thread-local 'calls' is named other than to read, assign or update its value: its address or a reference to it could reach another thread, which is not modeled (SPEC.md E.20, CONCUR-002, CONSTRUCT-107)" \
    "static_storage_refusals.cpp:86:19: error [unsupported-semantics]: verified function 'assignment_bound' has a body this implementation cannot state as a value: thread-local 'calls' is named other than to read, assign or update its value: its address or a reference to it could reach another thread, which is not modeled (SPEC.md E.20, CONCUR-002, CONSTRUCT-107)" \
    "static_storage_refusals.cpp:95:19: error [unsupported-semantics]: verified function 'computed_initializer' has a body this implementation cannot state as a value: thread-local 'calls' has an initializer that is neither 'constexpr' nor a literal: C++ may initialize it where it is first declared in each thread, running code there, which is not modeled (SPEC.md CONSTRUCT-107)" \
    "static_storage_refusals.cpp:104:14: error [unsupported-semantics]: verified function 'class_thread_local' has a body this implementation cannot state as a value: thread-local 'pair' has type 'Pair'; a thread-local variable is modeled for an integer, a floating value, 'bool' or an enumeration only, not 'volatile' (SPEC.md CONSTRUCT-107)" \
    "static_storage_refusals.cpp:112:19: error [unsupported-semantics]: verified function 'volatile_thread_local' has a body this implementation cannot state as a value: thread-local 'calls' has type 'volatile unsigned int'; a thread-local variable is modeled for an integer, a floating value, 'bool' or an enumeration only, not 'volatile' (SPEC.md CONSTRUCT-107)" \
    "static_storage_refusals.cpp:124:19: error [unsupported-semantics]: verified function 'refined_thread_local' has a body this implementation cannot state as a value: thread-local 'last' has a refined type, whose predicate the value an earlier call left need not satisfy, which is not modeled (SPEC.md CONSTRUCT-107)" \
    "static_storage_refusals.cpp:132:19: error [unsupported-semantics]: verified function 'lambda_thread_local' has a body this implementation cannot state as a value: thread-local 'seen' is declared in a lambda's body, which is not modeled (SPEC.md CONSTRUCT-107)" \
    "static_storage_refusals.cpp:144:14: error [unsupported-semantics]: verified function 'class_value_beside' has a body this implementation cannot state as a value: thread-local 'last' is declared in a body that uses a value of class type, which could run this function again before it returns and change the instance; a thread-local variable is modeled only in a body that runs no code but its own (SPEC.md E.20, CONCUR-002, CONSTRUCT-107)" \
    "static_storage_refusals.cpp:154:19: error [unsupported-semantics]: verified function 'jumped_past' has a body this implementation cannot state as a value: 'last' has thread storage and is not a constant: any code with access to it may change it, another thread's included, so no value read from it is stable without a thread model, which is not modeled (SPEC.md E.20, CONCUR-002, CONSTRUCT-107)" \
    "static_storage_refusals.cpp:184:14: error [unsupported-semantics]: verified function 'lambda_static' has a body this implementation cannot state as a value: local 'seen' has static storage and is not a constant: it keeps its value from one call to the next, and any code with access to it, another thread's included, may change it, so no value read from it is stable without a thread model, which is not modeled (SPEC.md E.19, CONCUR-002, CONSTRUCT-106)" \
    "static_storage_refusals.cpp:196:19: error [unsupported-semantics]: verified function 'read_global' has a body this implementation cannot state as a value: 'configured' has static storage and is not a constant: any code with access to it may change it, another thread's included, so no value read from it is stable without a thread model, which is not modeled (SPEC.md E.19, CONCUR-002, CONSTRUCT-108)" \
    "static_storage_refusals.cpp:202:15: error [unsupported-semantics]: verified function 'write_global' has a body this implementation cannot state as a value: 'configured' has static storage and is not a constant: any code with access to it may change it, another thread's included, so no value read from it is stable without a thread model, which is not modeled (SPEC.md E.19, CONCUR-002, CONSTRUCT-108)" \
    "static_storage_refusals.cpp:208:19: error [unsupported-semantics]: verified function 'incremented_global' has a body this implementation cannot state as a value: 'configured' has static storage and is not a constant: any code with access to it may change it, another thread's included, so no value read from it is stable without a thread model, which is not modeled (SPEC.md E.19, CONCUR-002, CONSTRUCT-108)" \
    "static_storage_refusals.cpp:215:19: error [unsupported-semantics]: verified function 'read_thread_local' has a body this implementation cannot state as a value: 'per_thread' has thread storage and is not a constant: any code with access to it may change it, another thread's included, so no value read from it is stable without a thread model, which is not modeled (SPEC.md E.20, CONCUR-002, CONSTRUCT-107)"

echo 'false constant claims and unmodeled static and thread storage refused'
