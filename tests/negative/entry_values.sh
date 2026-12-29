#!/usr/bin/env bash
# What a postcondition's `old(e)` cannot let through (SPEC.md 11.4, 11.10,
# VERIFIED-031, WORD-001, WORD-007).
#
# `old(e)` is `e` read in the entry state this implementation models across a
# call: the parameters, a reference parameter's object and the implicit
# object's members. A claim about an entry value that the body does not
# establish is refused by the kernel, and so is a caller relying on more than
# the postcondition says. `old` outside a postcondition is an ordinary name.
# State with no modeled entry value is refused by name: storage a pointer
# designates, a variable of static storage, `result`, a nested `old` and a
# constructor's members; a destructor's object is read only on entry. The
# accepted programs are in `fixtures/entry_values.cpp`, driven by
# `e2e/entry_values.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/entry-values.XXXXXX")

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
        if ! grep -qF "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

unmodeled() {
    echo "error [unsupported-semantics]: the postcondition of verified function '$1' is not modeled by this implementation: $2"
}

# VERIFIED-040. The same field and a scalar reference may observe the
# write, including a write carried across a loop.
refuse record_fields \
    "return path 'same_field path 1' does not satisfy its contract" \
    "return path 'same_scalar path 1' does not satisfy its contract" \
    "return path 'enclosing_object path 1' does not satisfy its contract" \
    "return path 'stale_field path 1' does not satisfy its contract" \
    "return path 'repeat_same path 1' does not satisfy its contract"

# SPEC: CONTRACT-009, VERIFIED-031, INTERACT-032
# A wrong claim about an entry value is refused: one relation the body does not
# establish, a reference parameter and a member the body changes while the
# contract claims they are unchanged (TRUST.md 36.3), and a caller relying on
# more than two calls establish. Were a call's entry value the value it
# leaves, its postcondition would be false and `twice` would follow from it.
refuse entry_wrong_claim \
    "entry_wrong_claim.cpp:10:2: error [kernel-rejection]: return path 'bump path 1' does not satisfy its contract" \
    "entry_wrong_claim.cpp:19:2: error [kernel-rejection]: return path 'unchanged path 1' does not satisfy its contract" \
    "entry_wrong_claim.cpp:30:6: error [kernel-rejection]: return path 'Counter::tick path 1' does not satisfy its contract" \
    "entry_wrong_claim.cpp:50:12: error [kernel-rejection]: return path 'twice path 1' does not satisfy its contract"

# SPEC: VERIFIED-030, VERIFIED-031, VERIFIED-039
refuse entry_aliases \
    "return path 'assume_separate path 1' does not satisfy its contract" \
    "return path 'assume_identical path 1' does not satisfy its contract" \
    "return path 'assume_joined path 1' does not satisfy its contract" \
    "return path 'assume_output_separate path 1' does not satisfy its contract"

# SPEC: SPECEXPR-002
# An entry value's operations owe definedness in the entry state, not in the
# state the call leaves.
refuse entry_undefined \
    "entry_undefined.cpp:15:2: error [kernel-rejection]: return path 'reset path 1' does not satisfy its contract"

# SPEC: CONTRACT-014
# An override owes the base's postcondition at the same entry values.
refuse entry_override \
    "entry_override.cpp:21:9: error [kernel-rejection]: override 'Weak::advance' does not guarantee the postcondition of 'Stepper::advance', which it overrides"

# SPEC: WORD-001, WORD-007
# A visible function named `old` does not make the form a call to it, wherever
# the postcondition writes it. Read as that call, `bump` claimed to leave `x`
# unchanged, and was PROVEN (TRUST.md 36.3); each form below claims of the
# entry value what holds only of the function's value.
refuse old_shadowed_by_function \
    "old_shadowed_by_function.cpp:18:2: error [kernel-rejection]: return path 'bump path 1' does not satisfy its contract"
refuse old_forms_in_postconditions \
    "old_forms_in_postconditions.cpp:20:12: error [proof-failure]: verified function 'after_implication' does not satisfy its contract" \
    "old_forms_in_postconditions.cpp:26:12: error [proof-failure]: verified function 'as_argument' does not satisfy its contract" \
    "old_forms_in_postconditions.cpp:32:12: error [proof-failure]: verified function 'under_quantifier' does not satisfy its contract" \
    "old_forms_in_postconditions.cpp:38:12: error [proof-failure]: verified function 'spaced' does not satisfy its contract" \
    "old_forms_in_postconditions.cpp:44:12: error [proof-failure]: verified function 'through_macro' does not satisfy its contract"

# SPEC: WORD-001, WORD-007, ADMISSIBLE-013
# Outside a postcondition `old` is an ordinary C++ name, which nothing here
# declares. Nor may a program name what the analysis text writes it as.
refuse entry_in_precondition \
    "entry_in_precondition.cpp:5:14: error [cpp-semantic]: use of undeclared identifier 'old'"
refuse entry_in_law \
    "entry_in_law.cpp:5:13: error [cpp-semantic]: use of undeclared identifier 'old'"
refuse entry_marker_named \
    "entry_marker_named.cpp:4:29: error [cppl-syntax]: '\$ol' is how C++L writes a postcondition's old(...) for Clang, so a program cannot name it" \
    "entry_marker_named.cpp:10:19: error [cppl-syntax]: '\$ol' is how C++L writes a postcondition's old(...) for Clang, so a program cannot name it"

# SPEC: CONTRACT-009, VERIFIED-031, STDMODEL-016, EDGECASE-070
# State with no modeled entry value.
refuse entry_pointee \
    "entry_pointee.cpp:15:2: error [kernel-rejection]: return path 'through_dereference path 1' does not satisfy its contract" \
    "entry_pointee.cpp:19:5: $(unmodeled through_arrow "reading 'cell' requires 'readable(cell)'")" \
    "entry_pointee.cpp:26:5: $(unmodeled through_subscript "reading 'p' requires 'readable(p)'")"
refuse entry_static_storage \
    "entry_static_storage.cpp:9:23: $(unmodeled bump "'old(...)' cannot read 'counter', which is not a parameter: the entry value of a variable of static storage is not modeled (SPEC.md 11.4)")"
refuse entry_nested \
    "entry_nested.cpp:6:23: $(unmodeled bump "'old(...)' cannot be nested: its operand is already read in the entry state (SPEC.md 11.4)")"
refuse entry_result \
    "entry_result.cpp:6:28: error [unsupported-semantics]: verified function 'bump' cannot be stated to the formal core: 'old(...)' cannot read 'result', which has no value in the entry state (SPEC.md 11.4)"

# SPEC: CONTRACT-011, CONTRACT-012, DEFINEDBEHAVIOR-010, EDGECASE-071
# A constructor's members have no entry value, so its postcondition may not read
# one, and a destructor's object is dead after it, so its postcondition reads
# one only on entry, a claim the kernel checks. An out-parameter has no entry
# value either: passing a local nothing assigned is a read of it.
refuse entry_constructor \
    "entry_constructor.cpp:9:53: error [unsupported-semantics]: the postcondition of constructor 'Counter::Counter' reads member 'this->count' in its entry state, where it holds no value"
refuse entry_destructor \
    "entry_destructor.cpp:11:52: error [kernel-rejection]: return path 'Counter::~Counter path 1' does not satisfy its contract"
refuse entry_out_parameter \
    "entry_out_parameter.cpp:16:10: error [kernel-rejection]: an operation in verified function 'fills' is not shown to have defined behavior: local 'value', declared without an initializer, is handed by reference to a call that is not shown to assign it before reading it, and is not shown to have been assigned before the call"

echo 'entry values refused wherever their state is not modeled or the claim is wrong'
