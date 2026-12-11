#!/usr/bin/env bash
# SPEC: UNSAFE-003, UNSAFE-005, EXCEPT-001, CLASS-005, CONSTRUCT-112
#
# Unsafe blocks reaching a structured binding's object and raising exceptions
# by other routes, attacked (SPEC.md UNSAFE-003, UNSAFE-005, EXCEPT-001,
# CLASS-005; TRUST.md TCB-UNSAFE-002, TCB-EXCEPT-003).
# `fixtures/negative/unsafe_routes_adv_bindings.cpp` writes a binding's object
# in a block through a reference local, an array's and a bit-field's names, a
# copy's neighbour, a callee, `const_cast` and an `auto&&` binding: each claim
# that the object kept its value is refused, and a binding of a binding and a
# lambda capturing a name are refused by name.
# `fixtures/negative/unsafe_routes_adv_throwing.cpp` calls, while a lock whose
# destructor requires `held == 0` holds 1, callees whose blocks raise through
# a function pointer, a lambda, a rethrow, a conversion and a copy: each call
# is refused as not shown not to end by an exception.
# `fixtures/negative/unsafe_routes_adv_try.cpp` declares a function-try-block,
# refused by name. None writes a program or is described as proven. The
# counterparts are proven and run by `e2e/unsafe_routes_adversarial.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/unsafe-routes-adversarial.XXXXXX")

# refuse <fixture> <standard> <diagnostic>...: refused with each diagnostic,
# writing no program and claiming nothing proven.
refuse() {
    local name="$1" standard="$2"
    shift 2
    local status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted in $standard" >&2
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
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason in $standard: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}


# kept <line:column> <function>: the claim that the object kept its value is
# refused on the only path.
kept() {
    echo "unsafe_routes_adv_bindings.cpp:$1: error [kernel-rejection]: return path '$2 path 1' does not satisfy its contract"
}

# unwinding <line:column> <function> <callee> <line>: the call is not shown not
# to end by an exception while the lock is alive.
unwinding() {
    echo "unsafe_routes_adv_throwing.cpp:$1: error [unsupported-semantics]: verified function '$2' has a body this implementation cannot state as a value: it calls '$3' at line $4 while local 'lock' is alive, and that call is not shown not to end by an exception, which would run the destructor of 'lock' where nothing shows what it is handed (SPEC.md CLASS-005, TRUST.md TCB-EXCEPT-003)"
}

unmodeled='error [unsupported-semantics]: verified function'
for standard in c++17 c++20; do
    # SPEC: UNSAFE-003, UNSAFE-005, CONSTRUCT-112
    # Whatever route reaches a binding's object, the block's write lands there.
    refuse unsafe_routes_adv_bindings "$standard" \
        "unsafe_routes_adv_bindings.cpp:44:19: $unmodeled 'nested_binding' has a body this implementation cannot state as a value: structured binding 'inner' names a member or element this implementation does not track as one modeled value" \
        "unsafe_routes_adv_bindings.cpp:78:19: $unmodeled 'captured' has a body this implementation cannot state as a value: structured binding 'a' is named in an expression with a side effect inside it" \
        "$(kept 41:17 via_reference)" \
        "$(kept 64:12 array_binding)" \
        "$(kept 75:17 bit_binding)" \
        "$(kept 100:12 copy_neighbour)" \
        "$(kept 111:17 handed)" \
        "$(kept 122:17 const_binding)" \
        "$(kept 133:17 forwarded)"

    # SPEC: EXCEPT-001, CLASS-005
    # Each route that may raise an exception is seen while a lock is alive.
    refuse unsafe_routes_adv_throwing "$standard" \
        "$(unwinding 113:19 pointer_caller pointer_risky 117)" \
        "$(unwinding 122:19 lambda_caller lambda_risky 126)" \
        "$(unwinding 131:19 rethrow_caller rethrow_risky 135)" \
        "$(unwinding 140:19 convert_caller convert_risky 144)" \
        "$(unwinding 149:19 copy_caller copy_risky 153)"

    # SPEC: EXCEPT-001
    refuse unsafe_routes_adv_try "$standard" \
        'unsafe_routes_adv_try.cpp:7:58: error [unsupported-semantics]: a function-try-block is not modeled on a verified function'
done

echo 'writes reaching bindings and exceptions raised by other routes in unsafe blocks are refused'
