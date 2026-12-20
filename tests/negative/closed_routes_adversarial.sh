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
# parentheses through a conversion that throws: each call is refused by the
# destructor's precondition on its exceptional continuation. It is described as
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

# unwinding <line:column> <function>: the exceptional continuation runs
# the destructor while the lock holds 1 (Annex K.2).
unwinding() {
    echo "closed_routes_adv_calls.cpp:$1: error [kernel-rejection]: call-site precondition for '$2 -> Lock::~Lock' is not proven"
}

# An aggregate initialized by parentheses needs C++20.
for standard in c++20 c++23 c++26; do
    # SPEC: EXCEPT-001, CLASS-005
    # Each construct a block holds that may throw is seen while a lock is alive.
    refuse closed_routes_adv_calls "$standard" \
        "$(unwinding 307:5 deleted_caller)" \
        "$(unwinding 316:5 member_ctor_caller)" \
        "$(unwinding 325:5 base_ctor_caller)" \
        "$(unwinding 334:5 range_increment_caller)" \
        "$(unwinding 343:5 range_begin_caller)" \
        "$(unwinding 352:5 binding_get_caller)" \
        "$(unwinding 361:5 capture_copy_caller)" \
        "$(unwinding 370:5 member_default_caller)" \
        "$(unwinding 379:5 inherited_default_caller)" \
        "$(unwinding 388:5 inherited_braced_caller)" \
        "$(unwinding 397:5 delete_converted_caller)" \
        "$(unwinding 406:5 paren_aggregate_caller)"
done

echo 'exceptions raised from what unsafe blocks hold are seen while a lock is alive'
