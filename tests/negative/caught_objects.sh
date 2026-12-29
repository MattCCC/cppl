#!/usr/bin/env bash
# SPEC: EXCEPTCONCUR-001, EXCEPTCONCUR-008, EXCEPTCONCUR-009
# RFC 0075; AGENTS.md 11, 16, 23
#
# What a handler that follows the exception object does not get to say.
#
# The object holds what its `throw` gave it and what a handler wrote to it,
# and nothing else. A claim of another value, of a handler standing behind the
# one that takes the object, of a base that is no unambiguous public base, of
# a write a rethrow forgot, or of an object whose `throw` this body does not
# see is refused by proof. A handler that could follow one object together
# with the handler around it, one whose object holds a refined member, is not
# followed member by member or is destroyed by code of the program, and one
# that takes the object by value are refused by name. The fixture `caught_objects.cpp` must fail for each of
# these reasons, stated where it was written, in every supported standard,
# and nothing in it may be described as proven. The accepted twin is driven by
# `e2e/caught_objects.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/caught-objects.XXXXXX")

body() {
    echo "error [unsupported-semantics]: verified function '$1' has a body this implementation cannot state as a value: $2"
}
unproven() {
    echo "caught_objects.cpp:$1: error [proof-failure]: verified function '$2' does not satisfy its contract"
}
path() {
    echo "caught_objects.cpp:$1: error [kernel-rejection]: return path '$2 path 2' does not satisfy its contract"
}

for standard in c++17 c++20 c++23 c++26; do
    status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/caught_objects.cpp" -o "$run/caught.$standard" \
        > "$run/caught.$standard.log" 2>&1 || status=$?
    if [ "$status" -ne 1 ]; then
        echo "caught_objects.cpp ended with status $status ($standard)" >&2
        cat "$run/caught.$standard.log" >&2
        exit 1
    fi
    if [ -e "$run/caught.$standard" ]; then
        echo "a program was produced for caught_objects.cpp ($standard)" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/caught.$standard.log"; then
        echo "caught_objects.cpp was described as proven ($standard)" >&2
        cat "$run/caught.$standard.log" >&2
        exit 1
    fi
    for diagnostic in \
        "$(unproven 52:16 read_wrong)" \
        "$(unproven 63:16 derived_behind)" \
        "$(unproven 76:22 base_member_wrong)" \
        "$(unproven 92:22 write_forgotten)" \
        "$(unproven 108:23 base_write_forgotten)" \
        "caught_objects.cpp:113:19: $(body again_inside "a rethrow 'throw;' inside a 'try' block of the handler at line 118 is not modeled: that handler follows the exception object by reference, and a handler of the 'try' block would take the same object (SPEC.md EXCEPTCONCUR-008)")" \
        "caught_objects.cpp:129:19: $(body unstated_inside "the handler at line 137 follows the object it catches inside the handler at line 134, which follows one too, and nothing states what is thrown there: it may be that handler's object again (SPEC.md EXCEPTCONCUR-008)")" \
        "$(path 151:22 unstated_claimed)" \
        "$(path 164:16 private_base)" \
        "$(path 177:16 ambiguous_base)" \
        "caught_objects.cpp:182:19: $(body copy_changed "the handler at line 188 catches an object of type 'Error' by value, which copies it by a constructor this implementation does not run; catch it by reference (SPEC.md EXCEPTCONCUR-008)")" \
        "caught_objects.cpp:198:19: $(body refined_member "the handler at line 203 follows the object it catches, and 'bounded' holds a member of a type stating a refinement (SPEC.md EXCEPTCONCUR-008)")" \
        "caught_objects.cpp:209:19: $(body unfollowed "the handler at line 214 reads its parameter 'linked' of type 'const Linked &', a class object this implementation does not follow member by member (SPEC.md EXCEPTCONCUR-008)")" \
        "caught_objects.cpp:228:19: $(body destroyed "the handler at line 233 reads its parameter 'guarded' of type 'const Guarded &', which is modeled only for an integer or a 'bool' caught by value, of a type stating no refinement (SPEC.md EXCEPTCONCUR-008)")"; do
        if ! grep -qF -- "$diagnostic" "$run/caught.$standard.log"; then
            echo "caught_objects.cpp did not fail for the stated reason ($standard): $diagnostic" >&2
            cat "$run/caught.$standard.log" >&2
            exit 1
        fi
    done
done
