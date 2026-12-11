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
# explicit specialization: each call is refused as not shown not to end by an
# exception. It writes no program and is described as proven nowhere. The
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

# unwinding <line:column> <function> <callee> <line>: the call is not shown not
# to end by an exception while the lock is alive.
unwinding() {
    echo "instantiated_routes_adv_calls.cpp:$1: error [unsupported-semantics]: verified function '$2' has a body this implementation cannot state as a value: it calls '$3' at line $4 while local 'lock' is alive, and that call is not shown not to end by an exception, which would run the destructor of 'lock' where nothing shows what it is handed (SPEC.md CLASS-005, TRUST.md TCB-EXCEPT-003)"
}

for standard in c++17 c++20; do
    # SPEC: EXCEPT-001, CLASS-005
    # Each instantiated class and each first use is seen while a lock is alive.
    refuse instantiated_routes_adv_calls "$standard" \
        "$(unwinding 311:19 block_extern_caller block_extern_risky 315)" \
        "$(unwinding 320:19 member_tl_caller member_tl_risky 324)" \
        "$(unwinding 329:19 template_member_tl_caller template_member_tl_risky 333)" \
        "$(unwinding 338:19 using_tl_caller using_tl_risky 342)" \
        "$(unwinding 347:19 derived_member_tl_caller derived_member_tl_risky 351)" \
        "$(unwinding 356:19 partial_ctor_caller partial_ctor_risky 360)" \
        "$(unwinding 365:19 member_class_ctor_caller member_class_ctor_risky 369)" \
        "$(unwinding 374:19 partial_conversion_caller partial_conversion_risky 378)" \
        "$(unwinding 383:19 member_class_conversion_caller member_class_conversion_risky 387)" \
        "$(unwinding 392:19 dependent_base_caller dependent_base_risky 396)" \
        "$(unwinding 401:19 partial_default_ctor_caller partial_default_ctor_risky 405)" \
        "$(unwinding 410:19 dependent_noexcept_caller dependent_noexcept_risky 414)" \
        "$(unwinding 419:19 explicit_dtor_caller explicit_dtor_risky 423)"
done

echo 'exceptions raised through instantiated classes and thread_local objects are seen while a lock is alive'
