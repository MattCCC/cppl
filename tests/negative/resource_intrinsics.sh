#!/usr/bin/env bash
# SPEC: MEM-024, MEM-025, MEM-026, MEM-027, MEM-028, MEM-031
# The resource specification intrinsics of the memory safety profile (RFC 0031
# MSP-045, MSP-047, MSP-055, MSP-056) refused, never compiled as unchecked calls.
#
# `resource_intrinsics` states `owns`, `alive`, `aliases`, `disjoint` and
# `borrows` where a rule admits them. Under `--cppl-profile=memory-safe` each
# clause is read as the intrinsic and refused by name, since no certificate is
# checked for one yet; one beside a member function of the same name is
# refused as ambiguous. Outside the profile none of the names is an intrinsic:
# each is ordinary C++, here a name nothing declares.
# `resource_intrinsics_operands` states intrinsics that ordinary lookup or
# argument-dependent lookup may also find, and operands no intrinsic takes,
# each refused by the rule it breaks. `resource_intrinsics_forms` states one
# under `||`, under a null test and inside an expression, each refused by the
# rule it breaks. Every error is pinned, in C++17, C++20, C++23 and C++26.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(cd "$(mktemp -d "$WORK/resource-intrinsics.XXXXXX")" && pwd)

# refuse <name> <standard> <options> <diagnostic>...: the unit is refused, no
# object is written, and exactly the stated errors are reported.
refuse() {
    local name="$1" standard="$2" options="$3"
    shift 3
    local log="$run/$name.$standard.log" object="$run/$name.$standard.o" status=0
    # shellcheck disable=SC2086 # the options are words
    (cd "$FIXTURES" && "$CPPL" "-std=$standard" $options -c "$name.cpp" -o "$object") > "$log" 2>&1 || status=$?
    if [ "$status" -ne 1 ]; then
        echo "$name ($standard, $options) ended with status $status, not a refusal" >&2
        cat "$log" >&2
        exit 1
    fi
    if [ -e "$object" ]; then
        echo "an object was written for $name ($standard, $options)" >&2
        exit 1
    fi
    local diagnostic errors=0
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$log"; then
            echo "$name ($standard, $options) did not fail for the stated reason: $diagnostic" >&2
            cat "$log" >&2
            exit 1
        fi
        errors=$((errors + 1))
    done
    if [ "$(grep -c 'error \[' "$log")" -ne "$errors" ]; then
        echo "$name ($standard, $options) was refused for more reasons than its cases state" >&2
        cat "$log" >&2
        exit 1
    fi
}

stated=resource_intrinsics.cpp
forms=resource_intrinsics_forms.cpp
unchecked='is a resource specification intrinsic of the memory safety profile (SPEC.md MEM-024); no contract stating one is checked yet, since no resource certificate is produced for the resource checker to check it by (RFC 0031 MSP-055)'
unmodeled='is not modeled by this implementation'
operands=resource_intrinsics_operands.cpp
keep() {
    printf "to keep the ordinary call, qualify it, as '::%s(...)' or 'ns::%s(...)', or call a member through 'this->'" "$1" "$1"
}
keep_alive=$(keep alive)
keep_owns=$(keep owns)
none='nor an ordinary call, since ordinary lookup finds no declaration of it (SPEC.md MEM-026)'
borrowed="'borrows' names first 'result', the pointer the function returns"
not_pointer="operand is neither a pointer parameter of the function nor 'result' of one returning a pointer (SPEC.md MEM-027)"

for standard in c++17 c++20 c++23 c++26; do
    refuse resource_intrinsics "$standard" --cppl-profile=memory-safe \
        "$stated:10:5: error [unsupported-semantics]: the precondition of verified function 'consume' $unmodeled: 'owns' $unchecked" \
        "$stated:13:5: error [unsupported-semantics]: the precondition of verified function 'observe' $unmodeled: 'alive' $unchecked" \
        "$stated:17:5: error [unsupported-semantics]: the postcondition of verified function 'lend' $unmodeled: 'borrows' $unchecked" \
        "$stated:25:9: error [unsupported-semantics]: the precondition of verified function 'Tracker::watch' $unmodeled: 'alive' here is ambiguous: it is the resource intrinsic, and ordinary lookup finds a declaration of it where the clause stands (SPEC.md MEM-026); $keep_alive; to state the intrinsic, rename the declaration"

    # The same names outside the profile are ordinary C++.
    refuse resource_intrinsics "$standard" "" \
        "$stated:10:14: error [cpp-semantic]: use of undeclared identifier 'owns'" \
        "$stated:13:23: error [cpp-semantic]: use of undeclared identifier 'alive'" \
        "$stated:13:35: error [cpp-semantic]: use of undeclared identifier 'aliases'" \
        "$stated:13:52: error [cpp-semantic]: use of undeclared identifier 'disjoint'" \
        "$stated:17:14: error [cpp-semantic]: use of undeclared identifier 'borrows'"
    if grep -qF 'resource specification intrinsic' "$run/resource_intrinsics.$standard.log"; then
        echo "an intrinsic was read outside the profile ($standard)" >&2
        exit 1
    fi

    # Ordinary lookup decides whether a call is the intrinsic (MEM-026), and its
    # operands whether it can be (MEM-027).
    refuse resource_intrinsics_operands "$standard" --cppl-profile=memory-safe \
        "$operands:19:5: error [unsupported-semantics]: the precondition of verified function 'held' $unmodeled: 'owns' here is ambiguous: it is the resource intrinsic, and ordinary lookup finds a declaration of it where the clause stands (SPEC.md MEM-026); $keep_owns; to state the intrinsic, rename the declaration" \
        "$operands:23:5: error [unsupported-semantics]: the precondition of verified function 'kept' $unmodeled: 'alive' here is ambiguous: it is the resource intrinsic, and argument-dependent lookup may find a declaration of it by an operand's type, which is not decided yet (SPEC.md MEM-026); $keep_alive; to state the intrinsic, rename the declaration" \
        "$operands:27:5: error [unsupported-semantics]: the precondition of verified function 'apart' $unmodeled: 'disjoint' $unchecked" \
        "$operands:31:5: error [unsupported-semantics]: the precondition of verified function 'counted' $unmodeled: 'owns' here is not the resource intrinsic, since its first $not_pointer, and an ordinary call in a contract under the memory safety profile is not checked yet (SPEC.md MEM-026); $keep_owns" \
        "$operands:35:5: error [unsupported-semantics]: the precondition of verified function 'paired' $unmodeled: 'aliases' here is neither the resource intrinsic, since its second $not_pointer, $none" \
        "$operands:39:5: error [unsupported-semantics]: the precondition of verified function 'spaced' $unmodeled: 'disjoint' here is neither the resource intrinsic, since its second operand is not an integral element count (SPEC.md MEM-027), $none" \
        "$operands:43:5: error [unsupported-semantics]: the postcondition of verified function 'lent' $unmodeled: 'borrows' here is neither the resource intrinsic, since its source is not a pointer or reference parameter of the function (SPEC.md MEM-027), $none" \
        "$operands:47:5: error [unsupported-semantics]: the postcondition of verified function 'passed' $unmodeled: 'borrows' here is neither the resource intrinsic, since $borrowed (SPEC.md MEM-027), $none" \
        "$operands:51:5: error [unsupported-semantics]: the precondition of verified function 'early' $unmodeled: 'borrows' here is neither the resource intrinsic, since $borrowed (SPEC.md MEM-027), $none"

    refuse resource_intrinsics_forms "$standard" --cppl-profile=memory-safe \
        "$forms:8:5: error [unsupported-semantics]: 'owns' states resources, so it stands only as a top-level conjunct of the clause, never under '||' (SPEC.md MEM-028)" \
        "$forms:11:5: error [unsupported-semantics]: 'owns' under a null test is refused: a guarded capability states only 'readable(p)' or 'writable(p)' of one object, until a rule of its own is specified (SPEC.md MEM-031)" \
        "$forms:14:5: error [unsupported-semantics]: 'alive(...)' stands inside an expression here, where no resource may: an intrinsic stands only as a top-level conjunct of the clause (SPEC.md MEM-028); to call an ordinary function, qualify it, as in '::alive(...)'"
done
echo 'resource intrinsics refused by name under the profile, ordinary C++ outside it, and refused by rule where no rule admits them'
