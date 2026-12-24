#!/usr/bin/env bash
# What a proof binding cannot let through (RFC 0061).
#
# A binding proves its proposition with evidence the kernel checks, and names it
# only for the statements after it. Where no proposition is written, it is the
# one the evidence establishes, and nothing else. Each program here is one step
# past that boundary and must be refused for that reason. The accepted twin is
# `fixtures/proof_bindings.cpp`, driven by `e2e/proof_bindings.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/proof-bindings.XXXXXX")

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

# SPEC: PROOF-017
# A body proves a written proposition, a `:` is followed by an annotation, a
# name binds once wherever it is in scope, and `const proof h = e;` is no
# binding: `const` keeps its C++ meaning.
refuse proof_binding_body_without_proposition \
    "proof_binding_body_without_proposition.cpp:11:17: error [cppl-syntax]: a binding proved by a body states the proposition it proves" \
    "write 'let every : P = { ... }'"
refuse proof_binding_empty_proposition \
    "proof_binding_empty_proposition.cpp:14:5: error [cppl-syntax]: 'let' binds a name"
refuse proof_binding_rebound \
    "proof_binding_rebound.cpp:15:9: error [elaboration]: 'e' is already bound in this proof"
refuse proof_binding_value_for_proposition \
    "proof_binding_value_for_proposition.cpp:11:32: error [elaboration]: 'e' states a proposition, which evidence or a body proves"
refuse proof_binding_const \
    "proof_binding_const.cpp:14:5: error [cppl-syntax]: 'const' does not begin a proof statement"
if sed "s/proof_binding_const//g" "$run/proof_binding_const.log" | { grep -qi "binding" && cat > /dev/null; }; then
    echo "'const proof' was described as a binding" >&2
    exit 1
fi

# SPEC: PROOF-015, PROOF-018
# Nothing is inferred from a name not yet in scope, from more arguments than
# the evidence quantifies over, or from a premise about the subject of an
# induction inside its arms.
refuse proof_binding_itself \
    "proof_binding_itself.cpp:11:13: error [elaboration]: no proof or assumed premise named 'e' is in scope here"
refuse proof_binding_extra_argument \
    "proof_binding_extra_argument.cpp:14:31: error [proof-failure]: law 'identity_fixed' is instantiated at more arguments than it quantifies over"
refuse proof_binding_induction_subject \
    "proof_binding_induction_subject.cpp:14:25: error [elaboration]: what 'small' states mentions the subject of an induction whose arms enclose this binding"

# SPEC: PROOF-016, PROOF-018
# The inferred proposition is the conclusion of a Law only where its premise is
# established, and it is never adapted to the goal it is then used for. The
# refusal names the clause that is owed, whichever way the Law was proven.
refuse proof_binding_open_premise \
    "proof_binding_open_premise.cpp:11:5: error [proof-failure]: 'step' does not prove what 's' states" \
    "every application premise must be proven here" \
    "proof_binding_open_premise.cpp:5:5"
refuse proof_binding_law_body \
    "proof_binding_law_body.cpp:20:5: error [proof-failure]: 'step' does not prove what 's' states" \
    "proof_binding_law_body.cpp:11:5" \
    "proof_binding_law_body.cpp:28:5: error [proof-failure]: 'every' establishes the goal only under premises not proven here" \
    "proof_binding_law_body.cpp:35:21: error [proof-failure]: law 'step' is instantiated at more arguments than it quantifies over"
refuse proof_binding_other_proposition \
    "proof_binding_other_proposition.cpp:16:5: error [proof-failure]: 'e' does not prove what law 'shifted' claims"

# SPEC: PROOF-019, PROOF-017, PROOF-015
# A value binding names a term of the type it writes, under a name nothing in
# scope has, for the rest of its block and not in its own value; a body is no
# term. The accepted twin is `fixtures/value_bindings.cpp`.
refuse value_binding_type \
    "value_binding_type.cpp:10:22: error [elaboration]: the value bound to 'twice' has type '@N', and the binding declares '@Z'"
refuse value_binding_rebound \
    "value_binding_rebound.cpp:12:9: error [elaboration]: 'twice' is already bound in this proof" \
    "value_binding_rebound.cpp:20:9: error [elaboration]: 'same' is already bound in this proof"
refuse value_binding_parameter \
    "value_binding_parameter.cpp:10:9: error [cpp-semantic]: redefinition of parameter 'n'"
refuse value_binding_scope \
    "value_binding_scope.cpp:14:22: error [cpp-semantic]: use of undeclared identifier 'twice'"
refuse value_binding_itself \
    "value_binding_itself.cpp:10:22: error [cpp-semantic]: use of undeclared identifier 'twice'"
refuse value_binding_body \
    "value_binding_body.cpp:10:5: error [elaboration]: the value binding 'twice' names a term, which no body writes"

# SPEC: PROOF-019, PROOF-016, INDUCT-005
# Each later statement reads the value itself: about the subject of an
# induction it is out of scope in the arms, a proposition false of it is not
# proven, and it owes its definedness where it is read.
refuse value_binding_subject \
    "value_binding_subject.cpp:20:33: error [elaboration]: 'n' is not in scope inside the arms of its own induction"
refuse value_binding_other_value \
    "value_binding_other_value.cpp:5:7: error [kernel-rejection]: proof 'off_by_one' does not establish what it claims"
refuse value_binding_undefined \
    "value_binding_undefined.cpp:6:7: error [kernel-rejection]: proof 'unguarded_quotient' does not establish what it claims" \
    "but eq(#0, 0) reduces to eq(#0, 0) while 0 reduces to 0"

echo 'proof bindings refused at every boundary'
