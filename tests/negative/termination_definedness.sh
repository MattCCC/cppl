#!/usr/bin/env bash
# SPEC: TERMINATION-005, TERMINATION-007, PURE-008, CLASS-021
#
# Measures and capability extents that are undefined where they are read, and
# recursions that do not descend on an edge between widths or through a
# dispatched call (`fixtures/negative/termination_definedness.cpp`): each is
# refused for its own reason in every supported standard. The accepted half is
# `e2e/termination_definedness.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/termination_definedness.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/termination_definedness.cpp" -o "$run/program" \
        > "$run/log" 2>&1 || status=$?
    if [ "$status" -eq 0 ] || [ -e "$run/program" ]; then
        echo "termination_definedness was accepted ($standard)" >&2
        cat "$run/log" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/log"; then
        echo "termination_definedness was described as proven ($standard)" >&2
        cat "$run/log" >&2
        exit 1
    fi
    for expected in \
        "17:5: error [kernel-rejection]: an operation in verified function 'applied_outside measure definedness' is not shown to have defined behavior" \
        "19:27: error [kernel-rejection]: recursive call 'applied_outside -> applied_outside' is not shown to be made at a smaller measure than its caller was entered with" \
        "28:20: error [kernel-rejection]: loop measure 'loop_outside loop at line 26 measure' is not shown to decrease on every iteration" \
        "37:5: error [kernel-rejection]: an operation in verified function 'divided_by_zero measure definedness' is not shown to have defined behavior" \
        "43:29: error [kernel-rejection]: an operation in verified function 'extent_outside capability extent' is not shown to have defined behavior" \
        "54:27: error [kernel-rejection]: recursive call 'same_half -> same_half' is not shown to be made at a smaller measure than its caller was entered with" \
        "80:12: error [kernel-rejection]: recursive call 'even -> odd' is not shown to be made at a smaller measure than its caller was entered with" \
        "105:16: error [kernel-rejection]: recursive call 'Pair::size -> walk' is not shown to be made at a smaller measure than its caller was entered with" \
        "113:12: error [kernel-rejection]: recursive call 'walk -> Node::size' is not shown to be made at a smaller measure than its caller was entered with"; do
        if ! grep -qF "termination_definedness.cpp:$expected" "$run/log"; then
            echo "termination_definedness ($standard) did not fail for the stated reason: $expected" >&2
            cat "$run/log" >&2
            exit 1
        fi
    done
done

echo 'no measure is taken as defined or as smaller without its proof'
