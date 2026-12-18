#!/usr/bin/env bash
# What proof `let` cannot let through (RFC 0024).
#
# A `let` proves its proposition with evidence the kernel checks, and names it
# only for the statements after it. Each program here is one step past that
# boundary and must be refused for that reason. The accepted twin is
# `fixtures/proof_let.cpp`, driven by `e2e/proof_let.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/proof-let.XXXXXX")

refuse() {
    local name="$1"
    shift
    local status=0
    "$CPPL" -std=c++20 --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted" >&2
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
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

kernel="error [kernel-rejection]: proof 'twice_at_zero_holds' does not establish law 'twice_at_zero'"

# SPEC: PROOF-014
# The evidence must prove exactly what the `let` states: an implication is not
# its conclusion where nothing in scope establishes its premise.
refuse let_wrong_evidence \
    "let_wrong_evidence.cpp:28:5: error [proof-failure]: 'identity_at_zero_holds' does not prove what 'z' states" \
    "every application premise must be proven here"

# SPEC: PROOF-012, PROOF-014
# Establishing every premise still leaves the claimed equality to check.
refuse let_wrong_conclusion \
    "let_wrong_conclusion.cpp:28:5: error [proof-failure]: 'identity_at_zero_holds' does not prove what 'z' states" \
    "it establishes " "and 'z' states "

# A body closes its proposition, and ends with the statement that does.
refuse let_open_body \
    "let_open_body.cpp:27:5: error [proof-failure]: proof 'twice_at_zero_holds' leaves a goal open" \
    "nothing in its body establishes Eq<u32>(#0, 0:u32)"
refuse let_extra_statement \
    "let_extra_statement.cpp:27:77: error [proof-failure]: 'z' is already established before this statement"

# SPEC: PROOF-015
# A premise bound inside a body goes out of scope with it, and a `let` cannot
# name itself while its proposition is being established.
refuse let_body_scope \
    "let_body_scope.cpp:28:5: error [elaboration]: no proof or assumed premise named 'k' is in scope here"
refuse let_self_reference \
    "let_self_reference.cpp:27:33: error [elaboration]: no proof or assumed premise named 'z' is in scope here"

# The kernel, not the elaborator, decides what holds: a false proposition is
# not established by reflexivity, and a fact established but never used does
# not close the goal.
refuse let_false "let_false.cpp:23:7: $kernel" \
    "reflexivity requires definitionally equal terms, but identity(1) reduces to 1 while 0 reduces to 0"
refuse let_unused "let_unused.cpp:23:7: $kernel"

refuse let_missing_evidence \
    "let_missing_evidence.cpp:27:5: error [cppl-syntax]: 'let' names a proposition and its evidence"

echo 'proof let refused at every boundary'
