#!/usr/bin/env bash
# RFC 0032: CLI-012, CLI-013, CLI-016, CLI-017, CLI-018
#
# SPEC: FFI-007
# Objective-C in checked code is refused by name. A message send, a block,
# `@try`, `@throw`, `@synchronized`, `@autoreleasepool`, a selector, and a
# parameter, local or aggregate holding an Objective-C object are each refused
# where they stand, in a body, a contract clause, a lambda and an unsafe block
# alike; under ARC, so are qualified locals, an aggregate ARC destroys and a
# bridged cast. None is read as C++, or skipped as if it did nothing. A
# checked caller owes a verified function's precondition, in an Objective-C++
# unit as in a C++ one; an Objective-C method calling it is not checked code
# (e2e/objective_cpp_programs.sh).
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/objective-c-in-checked-code.XXXXXX")

# ARC needs a runtime that has it: Apple's, or elsewhere the GNUstep runtime's
# ABI, which Clang compiles for whether or not that runtime is installed.
# Nothing here is linked, or compiled past the refusal.
arc=(-fobjc-arc)
if [ "$(uname -s)" != Darwin ]; then
    arc=(-fobjc-runtime=gnustep-2.0 -fobjc-arc)
fi

# refuse <name> <source> <diagnostic>... -- [option...]
#
# Compiles <source> to an object and fails unless it is refused, nothing is
# written, nothing is described as proven, and each diagnostic is reported.
refuse() {
    local name="$1" source="$2"
    shift 2
    local diagnostics=()
    while [ "$#" -gt 0 ] && [ "$1" != -- ]; do
        diagnostics+=("$1")
        shift
    done
    if [ "$#" -gt 0 ]; then
        shift
    fi
    local status=0
    "$CPPL" "$@" --cppl-trust-report -c "$source" -o "$run/$name.o" > "$run/$name.log" 2>&1 || status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name.o" ]; then
        echo "an object was produced for $name" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic
    for diagnostic in "${diagnostics[@]}"; do
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

outside='; Objective-C belongs outside checked code, in ordinary functions and methods'
object="an Objective-C object, which checked code does not model: under ARC it is retained and released implicitly, and a message to it runs a method chosen at run time (RFC 0032 CLI-016, CLI-017)$outside"
send="error [unsupported-semantics]: an Objective-C message send is not modeled in checked code: the method it runs is chosen at run time, by the receiver, and may do anything (RFC 0032 CLI-016)$outside"
exceptional="is not modeled in checked code: its paths end in Objective-C exceptions and their cleanup, which this implementation does not follow (RFC 0032 CLI-018)$outside"

# refused_at <name> <unit> <line> <diagnostic>: the refusal is reported on
# <line> of <unit>. Its column is not checked: Clang counts it in the text with
# macros expanded, and under ARC `__strong` and `__weak` are macros.
refused_at() {
    if ! grep -F -- "$4" "$run/$1.log" | { grep -qF "$2:$3:" && cat > /dev/null; }; then
        echo "$1 was not refused on line $3 of $2: $4" >&2
        cat "$run/$1.log" >&2
        exit 1
    fi
}

# count <name> <n>: <n> refusals, the first in each function and the first in
# each of its clauses, and no other diagnostic. A parameter is refused once, at
# the function, and a clause that uses it is refused where it does.
count() {
    if [ "$(grep -c 'error \[' "$run/$1.log")" != "$2" ]; then
        echo "$1 was not refused once a function:" >&2
        cat "$run/$1.log" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    unit=objective_c_in_checked_code.mm
    refuse "objective-c-$standard" "$FIXTURES/$unit" \
        "$unit:22:12: $send" \
        "$unit:26:14: $send" \
        "$unit:36:9: $send" \
        "$unit:44:34: $send" \
        "$unit:48:40: error [unsupported-semantics]: 'counter' has type 'Counter *', $object" \
        "$unit:56:38: error [unsupported-semantics]: 'holder' has type 'Holder', a type holding $object" \
        "$unit:57:24: error [unsupported-semantics]: an expression has type 'Holder', a type holding $object" \
        "$unit:65:14: error [unsupported-semantics]: 'counter' has type 'Counter *', $object" \
        "$unit:72:12: error [unsupported-semantics]: 'holder' has type 'Holder', a type holding $object" \
        "$unit:79:12: error [unsupported-semantics]: an Objective-C '@selector' is not modeled in checked code: a selector names a method chosen at run time (RFC 0032 CLI-016)$outside" \
        "$unit:85:11: error [unsupported-semantics]: 'one' has type 'int (^)()', a block, which checked code does not model: it runs whenever it is called, on storage it captured, and is copied and released implicitly (RFC 0032 CLI-017)$outside" \
        "$unit:94:5: error [unsupported-semantics]: an Objective-C '@try' $exceptional" \
        "$unit:105:9: error [unsupported-semantics]: an Objective-C '@throw' $exceptional" \
        "$unit:113:5: error [unsupported-semantics]: an Objective-C '@synchronized' is not modeled in checked code: it locks an object through the runtime and unlocks it on every exit, an exception's included (RFC 0032 CLI-018)$outside" \
        "$unit:121:5: error [unsupported-semantics]: an Objective-C '@autoreleasepool' is not modeled in checked code: it releases every object autoreleased in it when it ends (RFC 0032 CLI-017)$outside" \
        -- "-std=$standard" -fblocks
    count "objective-c-$standard" 15

    unit=objective_c_under_arc.mm
    name="under-arc-$standard"
    refuse "$name" "$FIXTURES/$unit" \
        "$unit:31:12: error [unsupported-semantics]: 'held' has type 'Strong', a type holding $object" \
        "$unit:36:38: error [unsupported-semantics]: 'held' has type 'Strong', a type holding $object" \
        "$unit:37:24: error [unsupported-semantics]: an expression has type 'Strong', a type holding $object" \
        "$unit:45:12: error [unsupported-semantics]: an ARC bridged cast is not modeled in checked code: it moves an object into or out of ARC's ownership (RFC 0032 CLI-017)$outside" \
        -- "-std=$standard" "${arc[@]}"
    refused_at "$name" "$unit" 17 "error [unsupported-semantics]: 'object' has type '__strong id', $object"
    refused_at "$name" "$unit" 24 "error [unsupported-semantics]: 'object' has type '__weak id', $object"
    count "$name" 6

    # RFC 0032: CLI-013
    # A checked caller owes the precondition, in either kind of unit.
    cp "$FIXTURES/objective_cpp_checked_caller.cpp" "$run/checked_caller.mm"
    for source in "$FIXTURES/objective_cpp_checked_caller.cpp" "$run/checked_caller.mm"; do
        refuse "checked-caller-$(basename "$source")-$standard" "$source" \
            "$(basename "$source"):20:12: error [proof-failure]: call-site precondition for 'checked_caller -> clamp' is not proven" \
            -- "-std=$standard"
    done
done
echo 'Objective-C in checked code refused by name, under ARC and without it'
