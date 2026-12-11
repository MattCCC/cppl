#!/usr/bin/env bash
# SPEC: EXCEPT-001, CLASS-005
#
# What an unsafe block holds that may throw, read closed, attacked (SPEC.md
# EXCEPT-001, CLASS-005; TRUST.md TCB-EXCEPT-003).
# `fixtures/negative/closed_routes_adv_calls.cpp` calls, while a lock whose
# destructor requires `held == 0` holds 1, callees whose blocks `delete` an
# object whose destructor throws, value-initialize aggregates whose member's
# or base's constructor throws or whose member's constructor has a default
# argument that throws, loop over ranges whose `begin` or increment throws,
# bind a tuple-like object whose `get` throws, capture by copy an object
# whose copy throws, construct through an inheriting constructor whose base's
# default argument throws, by parentheses and by braces, `delete` through a
# conversion to a pointer that throws and initialize an aggregate by
# parentheses through a conversion that throws: each call is refused as not
# shown not to end by an exception. It writes no program and is described as
# proven nowhere. The counterparts are proven and run by
# `e2e/closed_routes_adversarial.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/closed-routes-adversarial.XXXXXX")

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
    echo "closed_routes_adv_calls.cpp:$1: error [unsupported-semantics]: verified function '$2' has a body this implementation cannot state as a value: it calls '$3' at line $4 while local 'lock' is alive, and that call is not shown not to end by an exception, which would run the destructor of 'lock' where nothing shows what it is handed (SPEC.md CLASS-005, TRUST.md TCB-EXCEPT-003)"
}

# An aggregate initialized by parentheses needs C++20.
for standard in c++20 c++23; do
    # SPEC: EXCEPT-001, CLASS-005
    # Each construct a block holds that may throw is seen while a lock is alive.
    refuse closed_routes_adv_calls "$standard" \
        "$(unwinding 303:19 deleted_caller deleted_risky 307)" \
        "$(unwinding 312:19 member_ctor_caller member_ctor_risky 316)" \
        "$(unwinding 321:19 base_ctor_caller base_ctor_risky 325)" \
        "$(unwinding 330:19 range_increment_caller range_increment_risky 334)" \
        "$(unwinding 339:19 range_begin_caller range_begin_risky 343)" \
        "$(unwinding 348:19 binding_get_caller binding_get_risky 352)" \
        "$(unwinding 357:19 capture_copy_caller capture_copy_risky 361)" \
        "$(unwinding 366:19 member_default_caller member_default_risky 370)" \
        "$(unwinding 375:19 inherited_default_caller inherited_default_risky 379)" \
        "$(unwinding 384:19 inherited_braced_caller inherited_braced_risky 388)" \
        "$(unwinding 393:19 delete_converted_caller delete_converted_risky 397)" \
        "$(unwinding 402:19 paren_aggregate_caller paren_aggregate_risky 406)"
done

echo 'exceptions raised from what unsafe blocks hold are seen while a lock is alive'
