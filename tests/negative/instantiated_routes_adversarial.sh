#!/usr/bin/env bash
# SPEC: EXCEPT-001, CLASS-005
#
# Classes read as Clang instantiated them and `thread_local` variables
# initialized on their first use, in unsafe blocks read closed, attacked
# (SPEC.md EXCEPT-001, CLASS-005; TRUST.md TCB-EXCEPT-003).
# `fixtures/negative/instantiated_routes_adv_calls.cpp` calls, while a lock
# whose destructor requires `held == 0` holds 1, callees whose blocks use
# `thread_local` objects whose constructor throws -- declared again `extern`
# in the block, as static members by their class's name, of a class template
# and of a base, and through a using-declaration -- convert in a braced list
# through constructor and conversion function templates of a partial
# specialization and of a member class of a class template and through a
# dependent base's conversion, value-initialize an aggregate holding a
# partial specialization with a default constructor template, and destroy
# objects whose destructor is `noexcept(B)` with `B` false or belongs to an
# explicit specialization: each call is refused by the destructor's precondition
# on its exceptional continuation. No program is written or described as proven. The
# counterparts are proven and run by `e2e/instantiated_routes_adversarial.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/instantiated-routes-adversarial.XXXXXX")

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
    echo "instantiated_routes_adv_calls.cpp:$1: error [kernel-rejection]: call-site precondition for '$2 -> Lock::~Lock' is not proven"
}

for standard in c++17 c++20; do
    # SPEC: EXCEPT-001, CLASS-005
    # Each instantiated class and each first use is seen while a lock is alive.
    refuse instantiated_routes_adv_calls "$standard" \
        "$(unwinding 315:5 block_extern_caller)" \
        "$(unwinding 324:5 member_tl_caller)" \
        "$(unwinding 333:5 template_member_tl_caller)" \
        "$(unwinding 342:5 using_tl_caller)" \
        "$(unwinding 351:5 derived_member_tl_caller)" \
        "$(unwinding 360:5 partial_ctor_caller)" \
        "$(unwinding 369:5 member_class_ctor_caller)" \
        "$(unwinding 378:5 partial_conversion_caller)" \
        "$(unwinding 387:5 member_class_conversion_caller)" \
        "$(unwinding 396:5 dependent_base_caller)" \
        "$(unwinding 405:5 partial_default_ctor_caller)" \
        "$(unwinding 414:5 dependent_noexcept_caller)" \
        "$(unwinding 423:5 explicit_dtor_caller)"
done

echo 'exceptions raised through instantiated classes and thread_local objects are seen while a lock is alive'
