#!/usr/bin/env bash
# SPEC: CONSTRUCT-112, REFINEOBL-002, EXPR-002
#
# Aggregate initializers that leave out a nested member's braces, attacked
# (SPEC.md CONSTRUCT-112, REFINEOBL-002, EXPR-002).
# `fixtures/negative/brace_elision_adv_claims.cpp` claims each position one
# off -- a nested member, arrays of aggregates, an array member, a returned and
# an assigned list, a `std::array` member, one element for an array, an array
# of arrays and braces in the middle -- elides an unbounded value into a 2-bit
# bit-field and breaks a refined aggregate's predicate: each is refused.
# `fixtures/negative/brace_elision_adv_refused.cpp` leaves out the braces of a
# member with a base, of a base and of a member whose class declares a
# constructor, gives a member a value of a class deriving from its own or one
# whose copy runs a constructor the class provides,
# and a string literal for a character array, alone, braced, nested or in an
# array of records, before another element: each is refused by name. None writes a program or is described as proven. The true
# counterparts are proven and run by `e2e/brace_elision_adversarial.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/brace-elision-adversarial.XXXXXX")

# refuse <fixture> <standard> <diagnostic>...: refused with each diagnostic,
# writing no program and claiming nothing proven.
refuse() {
    local name="$1" standard="$2"
    shift 2
    local status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted in $standard" >&2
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
            echo "$name did not fail for the stated reason in $standard: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}


# claim <line:column> <function>: the contract is refused.
claim() {
    echo "brace_elision_adv_claims.cpp:$1: error [proof-failure]: verified function '$2' does not satisfy its contract"
}

# unmodeled <line:column> <function> <reason>: refused by name.
unmodeled() {
    echo "brace_elision_adv_refused.cpp:$1: error [unsupported-semantics]: verified function '$2' has a body this implementation cannot state as a value: $3"
}

# taken <line:column> <function> <local> <type>: a constructor or a base would
# take the element.
taken() {
    unmodeled "$1" "$2" "local '$3' of type '$4' is given an element without braces of its own, and its class declares a constructor, which would take that element, or has a base, whose braces would be left out too; neither is modeled"
}

# unstated <line:column> <function> <local> <type>: a value of a class this
# implementation does not copy into the member.
unstated() {
    unmodeled "$1" "$2" "local '$3' of type '$4' is not initialized by an aggregate initializer, so this body cannot state what each member holds"
}

# literal <line:column> <function> <local> <type>: a string literal initializes
# the character array, not its first element.
literal() {
    unmodeled "$1" "$2" "local '$3' of type '$4' is initialized from a string literal, and an array initialized from one is not modeled"
}

for standard in c++17 c++20; do
    # SPEC: CONSTRUCT-112, REFINEOBL-002, EXPR-002
    # Each position is matched as C++ matches it, and each element owes what
    # its member owes.
    refuse brace_elision_adv_claims "$standard" \
        "$(claim 63:14 partial_wrong)" \
        "$(claim 70:18 array_of_wrong)" \
        "$(claim 77:18 array_partial)" \
        "$(claim 84:12 array_member_wrong)" \
        "brace_elision_adv_claims.cpp:90:5: error [kernel-rejection]: return path 'returned path 1' does not satisfy its contract" \
        "$(claim 98:14 assigned)" \
        "$(claim 105:12 std_array_wrong)" \
        "$(claim 112:14 one_element_wrong)" \
        "$(claim 119:12 matrix_wrong)" \
        "$(claim 126:18 middle_braces)" \
        "brace_elision_adv_claims.cpp:132:19: error [kernel-rejection]: an operation in verified function 'bit_elided' is not shown to have defined behavior: unrepresentable bit-field store: 'x' of type 'unsigned int' is not shown to be a value of the unsigned 2-bit bit-field it is stored into" \
        "brace_elision_adv_claims.cpp:139:19: error [kernel-rejection]: this value is not shown to satisfy refinement type 'Ordered'"

    # SPEC: CONSTRUCT-112
    # Positions this implementation does not match are refused by name.
    refuse brace_elision_adv_refused "$standard" \
        "$(taken 41:19 based h.d Derived)" \
        "$(unmodeled 48:19 based_top "local 'd' of type 'const Derived' initializes its base 'Base' without braces of its own, and an initializer that leaves out a base's braces is not modeled")" \
        "$(taken 55:19 constructed w.c Ctor)" \
        "$(unstated 69:19 sliced h.b Base)" \
        "$(literal 85:19 text b.s 'unsigned char[4]')" \
        "$(literal 102:19 braced_text t.s 'char[4]')" \
        "$(literal 109:19 nested_text n.t.s 'char[4]')" \
        "$(literal 116:19 listed_text 'ts[0].s' 'char[4]')" \
        "$(unstated 128:19 copied_member h.own Own)"
done

echo 'elided braces matched off by one position or past what a member holds are refused'
