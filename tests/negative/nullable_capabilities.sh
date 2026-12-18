#!/usr/bin/env bash
# What a capability held only where a pointer is not null cannot let through
# (SPEC.md VERIFIED-046, RFC 0035).
#
# `nullable_capabilities_refused` writes through a pointer whose precondition
# states `p == nullptr || writable(p)` with no test, on the route that found it
# null and after a test of another pointer, writes through one stated
# `readable`, and hands one to a callee that owes `writable` whatever the
# pointer is: each is refused by name. `nullable_capabilities_forms` states the
# sized form and a test of another pointer, which are not read, and
# `nullable_capabilities_law` a trusted law admitting one. The accepted
# counterpart is `fixtures/nullable_capabilities.cpp`, driven by
# `e2e/nullable_capabilities.sh`. Every error is pinned.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(cd "$(mktemp -d "$WORK/nullable-capabilities.XXXXXX")" && pwd)

refuse() {
    local name="$1"
    shift
    local status=0
    (cd "$FIXTURES" && "$CPPL" -std=c++20 --cppl-trust-report "$name.cpp" -o "$run/$name") \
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
        errors=$((errors + 1))
    done
    if [ "$(grep -c 'error \[' "$run/$name.log")" -ne "$errors" ]; then
        echo "$name was refused for more reasons than its cases state" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

refused=nullable_capabilities_refused.cpp
unstated='has a body this implementation cannot state as a value'
untested="which the contract states only where 'out' is not null, and no test of 'out != nullptr' leads here"

# SPEC: VERIFIED-046, VERIFIED-038, VERIFIED-037
refuse nullable_capabilities_refused \
    "$refused:8:15: error [unsupported-semantics]: verified function 'unchecked' $unstated: writing through 'out' requires 'writable(out)', $untested" \
    "$refused:14:15: error [unsupported-semantics]: verified function 'null_route' $unstated: writing through 'out' requires 'writable(out)', $untested" \
    "$refused:22:15: error [unsupported-semantics]: verified function 'other_tested' $unstated: writing through 'out' requires 'writable(out)', $untested" \
    "$refused:30:15: error [unsupported-semantics]: verified function 'read_only' $unstated: writing through 'out' requires 'writable(out)', which was not established; 'p != nullptr' does not imply it" \
    "$refused:48:9: error [unsupported-semantics]: verified function 'nullable_to_strict' cannot be stated to the formal core: calling 'strict' requires 'writable(flag)', which is not established: the contract of 'nullable_to_strict' states it only where 'flag' is not null, and this call owes it whatever the pointer is"

# SPEC: VERIFIED-046
refuse nullable_capabilities_forms \
    "nullable_capabilities_forms.cpp:6:5: error [unsupported-semantics]: a memory capability combines only with '&&'" \
    "nullable_capabilities_forms.cpp:11:5: error [unsupported-semantics]: a memory capability combines only with '&&'"

# SPEC: VERIFIED-046, VERIFIED-044
refuse nullable_capabilities_law \
    "nullable_capabilities_law.cpp:6:5: error [unsupported-semantics]: trusted law 'device_flag' admits a capability under a null test, which only a contract's precondition states (SPEC.md VERIFIED-046)"
# SPEC: VERIFIED-046. Each comparison here leads to the null arm.
# shellcheck source=../support/nullable_routes.sh
source "$(dirname "$0")/../support/nullable_routes.sh"
nullable_routes refused > "$run/routes.cpp"
status=0
"$CPPL" -std=c++20 --cppl-trust-report "$run/routes.cpp" -o "$run/routes" > "$run/routes.log" 2>&1 || status=$?
test "$status" -eq 1
test ! -e "$run/routes"
for ((i = 0; i < 64; ++i)); do
    if ! grep -F "verified function 'route_$i' " "$run/routes.log" | grep -F "no test of 'p != nullptr' leads here" > /dev/null; then
        echo "missing null-route refusal for route_$i" >&2
        cat "$run/routes.log" >&2
        exit 1
    fi
done
test "$(grep -c 'error \[' "$run/routes.log")" -eq 64
echo 'capabilities under a null test refused where no test leads, past their form and in a trusted law'
