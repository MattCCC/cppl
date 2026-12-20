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
# and a function template's default argument: each call is refused by the
# destructor's precondition on its exceptional continuation. It is described as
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

# unwinding <line:column> <function>: the exceptional continuation runs
# the destructor while the lock holds 1 (Annex K.2).
unwinding() {
    echo "hidden_routes_adv_calls.cpp:$1: error [kernel-rejection]: call-site precondition for '$2 -> Lock::~Lock' is not proven"
}

# The rewritten `!=` needs C++20.
for standard in c++20 c++23 c++26; do
    # SPEC: EXCEPT-001, CLASS-005
    # Each route Clang runs without a spelled call is seen while a lock is alive.
    refuse hidden_routes_adv_calls "$standard" \
        "$(unwinding 237:5 vector_loop_caller)" \
        "$(unwinding 246:5 rewritten_caller)" \
        "$(unwinding 255:5 ctor_default_caller)" \
        "$(unwinding 264:5 dispatched_caller)" \
        "$(unwinding 273:5 array_destroyed_caller)" \
        "$(unwinding 282:5 base_initializer_caller)" \
        "$(unwinding 291:5 template_default_caller)" \
        "$(unwinding 300:5 std_array_loop_caller)" \
        "$(unwinding 309:5 c_array_loop_caller)" \
        "$(unwinding 318:5 loop_copy_caller)" \
        "$(unwinding 327:5 binding_copy_caller)"
done

echo 'exceptions raised by routes no call spells are seen while a lock is alive'
