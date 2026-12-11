#!/usr/bin/env bash
# SPEC: EXCEPT-001, CLASS-005
#
# What Clang runs that no call in an unsafe block spells, attacked (SPEC.md
# EXCEPT-001, CLASS-005; TRUST.md TCB-EXCEPT-003).
# `fixtures/negative/hidden_routes_adv_calls.cpp` calls, while a lock whose
# destructor requires `held == 0` holds 1, callees whose blocks raise through
# a conversion in a range-for loop over a `std::vector`, a `std::array` and a
# C array, a loop variable's and a structured binding's copy, a rewritten
# `!=`, a constructor's default argument, a virtual call through a base
# pointer, an array element's destructor, a base's default member initializer
# and a function template's default argument: each call is refused as not
# shown not to end by an exception. It writes no program and is described as
# proven nowhere. The counterparts are proven and run by
# `e2e/hidden_routes_adversarial.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/hidden-routes-adversarial.XXXXXX")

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

# unwinding <line:column> <function> <callee> <line>: the call is not shown not
# to end by an exception while the lock is alive.
unwinding() {
    echo "hidden_routes_adv_calls.cpp:$1: error [unsupported-semantics]: verified function '$2' has a body this implementation cannot state as a value: it calls '$3' at line $4 while local 'lock' is alive, and that call is not shown not to end by an exception, which would run the destructor of 'lock' where nothing shows what it is handed (SPEC.md CLASS-005, TRUST.md TCB-EXCEPT-003)"
}

# The rewritten `!=` needs C++20.
for standard in c++20 c++23; do
    # SPEC: EXCEPT-001, CLASS-005
    # Each route Clang runs without a spelled call is seen while a lock is alive.
    refuse hidden_routes_adv_calls "$standard" \
        "$(unwinding 233:19 vector_loop_caller vector_loop_risky 237)" \
        "$(unwinding 242:19 rewritten_caller rewritten_risky 246)" \
        "$(unwinding 251:19 ctor_default_caller ctor_default_risky 255)" \
        "$(unwinding 260:19 dispatched_caller dispatched_risky 264)" \
        "$(unwinding 269:19 array_destroyed_caller array_destroyed_risky 273)" \
        "$(unwinding 278:19 base_initializer_caller base_initializer_risky 282)" \
        "$(unwinding 287:19 template_default_caller template_default_risky 291)" \
        "$(unwinding 296:19 std_array_loop_caller std_array_loop_risky 300)" \
        "$(unwinding 305:19 c_array_loop_caller c_array_loop_risky 309)" \
        "$(unwinding 314:19 loop_copy_caller loop_copy_risky 318)" \
        "$(unwinding 323:19 binding_copy_caller binding_copy_risky 327)"
done

echo 'exceptions raised by routes no call spells are seen while a lock is alive'
