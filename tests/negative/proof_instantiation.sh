#!/usr/bin/env bash
# SPEC: ERASE-019, ERASE-005, ERASE-006, LAW-008
# TRUST.md TCB-SOURCE-010; AGENTS.md 11, 16, 23
#
# Proof-only text instantiates nothing the program run does not.
#
# A class template's specialization is instantiated once, at its first use, and
# what it declares and computes then stays for the rest of the unit. Proof-only
# text is C++ in the program verified alone, so a use only it makes would change
# what ordinary C++ after it means there and nowhere in the program run: a friend
# the instantiation defines makes a detection idiom answer otherwise
# (fixtures/include/stateful_friend.hpp), and a contract is verified for a
# program that is not the one run. Each refused fixture below would verify
# `which()` returning 1 while the program prints 0, from proof-only text of a
# different kind; each is refused where that text uses the template, with that
# diagnostic alone, and leaves nothing behind. The accepted half uses standard
# templates, templates of data alone, the program's own classes and the
# specializations their definitions complete in every proof-only position, and
# is verified and run with `E::A` 0.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/proof-instantiation.XXXXXX")
cases_begin "$run/cases"

# refuse <name> <diagnostic>: refused with that diagnostic and no other error,
# with no executable and no runtime projection written.
refuse() {
    local name="$1" message="$2" standard="${3:-c++20}"
    local status=0
    "$CPPL" "-std=$standard" "$FIXTURES/negative/$name.cpp" -o "$run/$name" --cppl-trust-report \
        "--cppl-emit-projection=$run/$name.runtime.ii" > "$run/$name.log" 2>&1 || status=$?
    if [ "$status" -eq 0 ]; then
        echo "$name was accepted" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ "$status" -ne 1 ] || grep -qE 'PROVEN|C\+\+L Trust Report' "$run/$name.log"; then
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ] || [ -e "$run/$name.runtime.ii" ]; then
        echo "a program was written for $name" >&2
        exit 1
    fi
    if ! grep -Fq "$message" "$run/$name.log"; then
        echo "$name was not refused because: $message" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ "$(grep -c 'error \[' "$run/$name.log")" -ne 1 ]; then
        echo "$name was refused with more than its one diagnostic:" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

because="where the program run does not, so the program verified would not be the program run (SPEC.md ERASE-019)"

case_run refuse proof_instantiation_completion \
    "proof-only text may instantiate a template before the definition of 'S', $because" c++17
case_run refuse proof_instantiation_lookup \
    "proof-only text may instantiate a concept whose lookup can change for 'S', $because"

# A class or an enumeration of the program handed to the standard library: the
# library looks functions up for it where it is instantiated, and one the unit
# first declares after the proof-only text is found in the program run alone.
found_later() {
    echo "proof-only text may instantiate a template of the standard library for 'S' before the declaration of \
'$1', which the library may find for it, $because"
}
case_run refuse proof_instantiation_library_lookup "$(found_later swap)"
case_run refuse proof_instantiation_library_call "$(found_later operator==)" c++17
case_run refuse proof_instantiation_library_alias "$(found_later swap)" c++17
case_run refuse proof_instantiation_library_using "$(found_later swap)"
case_run refuse proof_instantiation_library_header "$(found_later swap)" c++23
case_run refuse proof_instantiation_library_member "$(found_later swap)"
case_run refuse proof_instantiation_library_held "$(found_later swap)" c++17

case_run refuse proof_instantiation_explicit_receiver \
    "proof-only text may instantiate 'Tally::holds', a member template of 'Tally', $because" c++23
set_zero="error [unsupported-semantics]: proof-only text may instantiate 'Set<0>', a specialization of 'Set', a template \
declared outside the standard library"

# The Law's parameter, the audit's case: projected as a definition taking Set<0>
# by value.
case_run refuse proof_instantiation_law "proof_instantiation_law.cpp:11:48: $set_zero, $because"
# A contract reading a parameter the function holds by reference.
case_run refuse proof_instantiation_contract "proof_instantiation_contract.cpp:11:16: $set_zero, $because"
# A contract on a declaration, which completes no parameter type: the clause's
# probe, a definition, would complete the one it takes by value.
case_run refuse proof_instantiation_declaration "proof_instantiation_declaration.cpp:11:67: $set_zero, $because"
# A ghost declaration, which the program run never has (SPEC.md ERASE-011).
case_run refuse proof_instantiation_ghost "proof_instantiation_ghost.cpp:12:65: $set_zero, $because"
# The argument a proof's step instantiates another proof at.
case_run refuse proof_instantiation_proof_step "proof_instantiation_proof_step.cpp:25:68: $set_zero, $because"
# A refinement predicate; the program run keeps the alias alone.
case_run refuse proof_instantiation_refinement "proof_instantiation_refinement.cpp:9:74: $set_zero, $because"
# The payload a case split on a runtime path binds.
case_run refuse proof_instantiation_case_split "proof_instantiation_case_split.cpp:15:33: $set_zero, $because"
# A loop invariant.
case_run refuse proof_instantiation_invariant "proof_instantiation_invariant.cpp:15:71: $set_zero, $because"
# A standard template is trusted, and what it is instantiated at is not, though
# only an alias of the program's names it.
case_run refuse proof_instantiation_standard_argument \
    "proof_instantiation_standard_argument.cpp:14:48: $set_zero, $because"
# A template of data alone is inert, and what it is instantiated at is not.
case_run refuse proof_instantiation_carried \
    "proof_instantiation_carried.cpp:17:79: $set_zero, through 'Crate<Set<0>>', $because"
# A template of data alone, named where its arguments are deduced, which
# deduces every guide written for it.
case_run refuse proof_instantiation_deduction_guide \
    "proof_instantiation_deduction_guide.cpp:30:13: error [unsupported-semantics]: proof-only text may instantiate 'Crate', \
a template declared outside the standard library, $because"
# A verified template's clause, instantiated with each specialization of it.
case_run refuse proof_instantiation_template_clause "proof_instantiation_template_clause.cpp:10:16: $set_zero, $because"
# A function template overload resolution only considers, and deduces.
case_run refuse proof_instantiation_overload_candidate \
    "proof_instantiation_overload_candidate.cpp:29:13: error [unsupported-semantics]: proof-only text may instantiate 'twice', \
a template declared outside the standard library that overload resolution for 'twice' considers, $because"
# A built-in operator on an enumeration, chosen over an operator template that
# overload resolution deduces too.
case_run refuse proof_instantiation_operator_candidate \
    "proof_instantiation_operator_candidate.cpp:28:14: error [unsupported-semantics]: proof-only text may instantiate \
'operator==', a template declared outside the standard library that overload resolution for 'operator==' \
considers, $because"
# A member template of a class that is no template.
case_run refuse proof_instantiation_member_template \
    "proof_instantiation_member_template.cpp:18:42: error [unsupported-semantics]: proof-only text may instantiate \
'Holder::plus', a member template of 'Holder', $because"
# A variable template's specialization, in the Law's parameter type.
case_run refuse proof_instantiation_variable_template \
    "proof_instantiation_variable_template.cpp:13:59: error [unsupported-semantics]: proof-only text may instantiate 'small', \
a variable template or its specialization, declared outside the standard library, $because"
# An alias template whose substitution evaluates an expression, though the
# type it forms is a fundamental one.
case_run refuse proof_instantiation_alias_template \
    "proof_instantiation_alias_template.cpp:14:40: error [unsupported-semantics]: proof-only text may instantiate 'Word', \
a template declared outside the standard library, $because"

# A class of the program's own completes the specialization it holds in the
# program run too, but what its template defines only on demand, which a use
# need not name, is still followed: a data member's initializer beyond a
# literal, a virtual function, an assignment, a constructor and a friend
# template.
through_holder="through 'Holder', through 'operator==', which overload resolution for 'operator==' considers"
case_run refuse proof_instantiation_completed_initializer \
    "proof_instantiation_completed_initializer.cpp:28:14: error [unsupported-semantics]: proof-only text may instantiate \
'Loader<0>', a specialization of 'Loader', a template declared outside the standard library, $through_holder, $because"
case_run refuse proof_instantiation_completed_virtual \
    "proof_instantiation_completed_virtual.cpp:32:14: error [unsupported-semantics]: proof-only text may instantiate \
'Viewer<0>', a specialization of 'Viewer', a template declared outside the standard library, $through_holder, $because"
case_run refuse proof_instantiation_completed_assignment \
    "proof_instantiation_completed_assignment.cpp:33:14: error [unsupported-semantics]: proof-only text may instantiate \
'Assigned<0>', a specialization of 'Assigned', a template declared outside the standard library, $through_holder, $because"
case_run refuse proof_instantiation_completed_constructor \
    "proof_instantiation_completed_constructor.cpp:29:14: error [unsupported-semantics]: proof-only text may instantiate \
'Built<0>', a specialization of 'Built', a template declared outside the standard library, $through_holder, $because"
case_run refuse proof_instantiation_completed_friend_template \
    "proof_instantiation_completed_friend_template.cpp:32:14: error [unsupported-semantics]: proof-only text may instantiate \
'Paired<0>', a specialization of 'Paired', a template declared outside the standard library, $through_holder, $because"
# What a completed specialization is instantiated at, and the types it holds
# its data members at, are checked as any other use's.
case_run refuse proof_instantiation_completed_argument \
    "proof_instantiation_completed_argument.cpp:27:14: $set_zero, through 'Boxed<Set<0>>', $through_holder, $because"
case_run refuse proof_instantiation_completed_field \
    "proof_instantiation_completed_field.cpp:32:14: $set_zero, through 'Carrier<Wrapper>', $through_holder, $because"
# A pointer member completes nothing, and is judged by what it points to.
case_run refuse proof_instantiation_completed_pointer \
    "proof_instantiation_completed_pointer.cpp:23:14: $set_zero, $through_holder, $because"
# A held class that is no specialization is judged as any class of the
# program's own.
case_run refuse proof_instantiation_completed_ordinary \
    "proof_instantiation_completed_ordinary.cpp:32:14: error [unsupported-semantics]: proof-only text may instantiate \
'Inner::plus', a member template of 'Inner', $through_holder, $because"
# A specialization the author wrote out is judged by what it declares, not by
# its template.
case_run refuse proof_instantiation_completed_written \
    "proof_instantiation_completed_written.cpp:36:14: error [unsupported-semantics]: proof-only text may instantiate \
'Plain::measure', a member template of 'Plain<0>', $through_holder, $because"

# The accepted half: the same stateful templates, and proof-only text of every
# kind using only what cannot change them. Verified as run: E::A is 0.
accept() {
    "$CPPL" -std=c++17 -DCOMPLETE_FIRST -c "$FIXTURES/negative/proof_instantiation_completion.cpp" \
        -o "$run/complete.o" --cppl-trust-report > "$run/complete.log"
    grep -Eq '^Function contracts proven: +2$' "$run/complete.log"
    local declared
    for declared in proof_instantiation_library_lookup proof_instantiation_library_header; do
        "$CPPL" -std=c++20 -DDECLARED_FIRST -c "$FIXTURES/negative/$declared.cpp" \
            -o "$run/$declared.o" --cppl-trust-report > "$run/$declared.log"
        grep -Eq '^Function contracts proven: +2$' "$run/$declared.log"
    done
    # A modeled class and a member declared in full with it look nothing up.
    "$CPPL" -std=c++20 -DPLAIN_MEMBER -c "$FIXTURES/negative/proof_instantiation_library_member.cpp" \
        -o "$run/plain_member.o" --cppl-trust-report > "$run/plain_member.log"
    grep -Eq '^Function contracts proven: +2$' "$run/plain_member.log"
    if ! "$CPPL" -std=c++20 "$FIXTURES/proof_instantiation.cpp" -o "$run/accepted" --cppl-trust-report \
        > "$run/accepted.log" 2>&1; then
        echo "the accepted half was refused" >&2
        cat "$run/accepted.log" >&2
        exit 1
    fi
    local printed
    printed=$("$run/accepted")
    if [ "$printed" != "0 3 0 0 5" ]; then
        echo "the accepted half printed '$printed', not '0 3 0 0 5'" >&2
        exit 1
    fi
    grep -Eq '^Laws proven: +1$' "$run/accepted.log"
    grep -Eq '^Proof declarations proven: +1$' "$run/accepted.log"
    grep -Eq '^Function contracts proven: +4$' "$run/accepted.log"
    grep -Eq '^Unresolved obligations: +0$' "$run/accepted.log"
}
case_run accept

cases_end
echo "proof-only text instantiated nothing the program run does not"
