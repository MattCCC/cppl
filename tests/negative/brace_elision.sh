#!/usr/bin/env bash
# SPEC: CONSTRUCT-112, REFINEOBL-002, EXPR-002
# Braces left out of a nested member, refused where a claim misreads them
# (`fixtures/negative/brace_elision_claims.cpp`): which member an elided element
# initializes, what a member no element reaches holds, and the order of the
# elements' effects, each at its own contract; a refined member an elided
# element does not satisfy; and braces left out of a member whose class has a
# constructor or a base, by name. None may be described as proven. The
# accepted half is `fixtures/brace_elision.cpp`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/brace_elision.XXXXXX")
log="$run/claims.log"
status=0
"$CPPL" -std=c++20 --cppl-trust-report "$FIXTURES/brace_elision_claims.cpp" -o "$run/claims" > "$log" 2>&1 ||
    status=$?
if [ "$status" -eq 0 ] || [ -e "$run/claims" ]; then
    echo "brace_elision_claims was accepted" >&2
    cat "$log" >&2
    exit 1
fi
if grep -qE "PROVEN|C\+\+L Trust Report" "$log"; then
    echo "brace_elision_claims was described as proven" >&2
    cat "$log" >&2
    exit 1
fi

at="brace_elision_claims.cpp"
claim() {
    echo "$at:$1: error [proof-failure]: verified function '$2' does not satisfy its contract"
}
named="is given an element without braces of its own, and its class declares a constructor, which would take that element, or has a base, whose braces would be left out too; neither is modeled"

for diagnostic in \
    "$(claim 59:14 shifted)" "$(claim 66:16 defaulted)" "$(claim 73:12 grid)" "$(claim 80:18 points)" \
    "$(claim 88:12 reordered)" \
    "$at:94:28: error [kernel-rejection]: this value is not shown to satisfy refinement type 'Small'" \
    "$at:98:19: error [unsupported-semantics]: verified function 'constructed' has a body this implementation cannot state as a value: local 'b.b' of type 'Boxed' $named" \
    "$at:105:19: error [unsupported-semantics]: verified function 'based' has a body this implementation cannot state as a value: local 'o.d' of type 'Derived' $named"; do
    if ! grep -qF "$diagnostic" "$log"; then
        echo "brace_elision_claims did not fail for the stated reason: $diagnostic" >&2
        cat "$log" >&2
        exit 1
    fi
done
