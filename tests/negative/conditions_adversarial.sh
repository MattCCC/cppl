#!/usr/bin/env bash
# SPEC: EXPR-007, EXPR-015, EXPR-022, ARITH-006, CONSTRUCT-112, DEFINEDBEHAVIOR-001
#
# Conditions that call `bool` functions, a `bool` used as an integer, and
# structured bindings to bit-fields, attacked (SPEC.md EXPR-007, EXPR-015,
# EXPR-022, CONSTRUCT-112; TRUST.md TCB-UNSAFE-004).
# `fixtures/negative/conditions_adv_effects.cpp` puts a call that writes its
# reference argument where C++ runs it only on some paths or before or after a
# read, a call to a function whose unsafe block writes through its `const`
# reference in a condition, and a `bool` call as an array index: each is
# refused by name. An increment in the right operand of `||` is lowered on the
# route that runs it, and a contract counting it on the other is refused.
# `fixtures/negative/conditions_adv_claims.cpp` claims one step past what a
# `bool` call or parameter gives -- a selected arm, a stale result, a product,
# a sum, a count, a comparison with 1 or with another call, a nested call, a
# switch, a loop stopping at `n` or one past it, a do-while, an assignment in
# an argument and a precondition owed where `&&` reaches the call -- and each
# claim is refused. `fixtures/negative/conditions_adv_bindings.cpp` reads a
# copy's name after a write to the object, the wrong name, a `bool` bit-field
# promoted, stores 16 into 4- and 5-bit bit-fields and 4 into a 2-bit
# enumeration one through their names, increments a 32-bit bit-field through
# its name past its type, and divides by a `bool` and multiplies one plus a
# `bool` past `int`: each is refused. None writes a program or is described as
# proven. The true counterparts are proven and run by
# `e2e/conditions_adversarial.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/conditions-adversarial.XXXXXX")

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


# unmodeled <line:column> <function> <reason>: the body is refused by name.
unmodeled() {
    echo "conditions_adv_effects.cpp:$1: error [unsupported-semantics]: verified function '$2' has a body this implementation cannot state as a value: $3"
}

# claim <kind> <line:column> <function>: the contract is refused.
claim() {
    echo "conditions_adv_claims.cpp:$2: error [$1]: verified function '$3' does not satisfy its contract"
}

# path <kind> <line:column> <function> <path>: the return path is refused.
path() {
    echo "$5.cpp:$2: error [$1]: return path '$3 path $4' does not satisfy its contract"
}

# undefined <line:column> <function> <what>: an operation is not shown to have
# defined behavior.
undefined() {
    echo "conditions_adv_bindings.cpp:$1: error [kernel-rejection]: an operation in verified function '$2' is not shown to have defined behavior: $3"
}

# stored <line:column> <function> <value> <type> <bit-field>: the store does not
# fit the bit-field.
stored() {
    undefined "$1" "$2" "unrepresentable bit-field store: '$3' of type '$4' is not shown to be a value of the $5 bit-field it is stored into"
}

mutating='a mutating call requires a sequenced statement, initializer or assignment'
claims=conditions_adv_claims
bindings=conditions_adv_bindings
for standard in c++17 c++20; do
    # SPEC: EXPR-015, EXPR-022
    # A call's effect where C++ runs it only on some paths, or ordered against a
    # read, is refused by name.
    refuse conditions_adv_effects "$standard" \
        "$(unmodeled 37:19 skipped_effect "$mutating")" \
        "$(unmodeled 47:19 ordered "$mutating")" \
        "$(unmodeled 57:19 read_first "$mutating")" \
        "$(unmodeled 67:19 arms "$mutating")" \
        "$(unmodeled 76:19 looped "$mutating")" \
        "$(path kernel-rejection 93:16 short_increment 1 conditions_adv_effects)" \
        "$(unmodeled 98:19 sneaked "'sneaky' has unsafe code that may write what it is handed, so a call to it requires a statement, initializer or assignment of its own (TRUST.md TCB-UNSAFE-004)")" \
        "$(unmodeled 108:19 indexed 'a symbolic array index must be an integer this implementation models')"
    # The increment runs only where `x > 5u` is false, so the contract counting
    # it is refused on the route where `x > 5u` holds alone.
    if grep -qF "return path 'short_increment path 2'" "$run/conditions_adv_effects.log"; then
        echo "short_increment was refused where its increment runs in $standard" >&2
        exit 1
    fi

    # SPEC: EXPR-007, EXPR-015
    # Each claim is false where the `bool` takes its other value.
    refuse conditions_adv_claims "$standard" \
        "$(path proof-failure 50:20 selected 2 "$claims")" \
        "$(claim proof-failure 48:5 selected)" \
        "$(path proof-failure 59:16 stale 1 "$claims")" \
        "$(claim proof-failure 54:5 stale)" \
        "$(claim proof-failure 69:12 bool_factor)" \
        "$(claim proof-failure 76:12 bool_param_product)" \
        "$(path kernel-rejection 82:12 summed 1 "$claims")" \
        "$(path proof-failure 91:12 condition_variable 2 "$claims")" \
        "$(claim proof-failure 86:5 condition_variable)" \
        "conditions_adv_claims.cpp:97:20: error [kernel-rejection]: call-site precondition for 'owed_wrongly -> small' is not proven" \
        "$(claim proof-failure 106:12 wrapped)" \
        "$(path kernel-rejection 115:12 compared 2 "$claims")" \
        "$(path kernel-rejection 124:12 differ 2 "$claims")" \
        "$(path kernel-rejection 133:12 nested 2 "$claims")" \
        "$(path proof-failure 143:20 switched 2 "$claims")" \
        "$(claim proof-failure 137:5 switched)" \
        "$(path kernel-rejection 158:12 looped 1 "$claims")" \
        "$(path kernel-rejection 169:12 do_looped 1 "$claims")" \
        "$(path kernel-rejection 182:12 counted 1 "$claims")" \
        "$(path kernel-rejection 192:12 assigned 2 "$claims")" \
        "$(claim proof-failure 201:12 tallied)" \
        "$(path kernel-rejection 210:16 sneaked_local 1 "$claims")"

    # SPEC: CONSTRUCT-112, ARITH-006, DEFINEDBEHAVIOR-001
    # Names bound to bit-fields read and store what the bit-field holds, and a
    # `bool` used as an integer is 0 or 1.
    refuse conditions_adv_bindings "$standard" \
        "$(path kernel-rejection 47:12 copy_later_write 1 "$bindings")" \
        "$(path kernel-rejection 56:12 swapped 1 "$bindings")" \
        "$(path kernel-rejection 64:12 ready_read 1 "$bindings")" \
        "$(path kernel-rejection 81:12 looped 1 "$bindings")" \
        "$(stored 89:5 too_wide 16 'unsigned int' 'unsigned 4-bit')" \
        "$(stored 98:5 signed_store 16 int 'signed 5-bit')" \
        "$(stored 107:5 enum_store 4 Mode 'unsigned 2-bit')" \
        "$(undefined 116:5 signed_increment "signed overflow: 'w.s#0 + 1' on the signed type 'int' is not shown to stay within 'int'")" \
        "conditions_adv_bindings.cpp:126:14: error [proof-failure]: verified function 'unsigned_increment' does not satisfy its contract" \
        "$(undefined 132:12 divided "division by zero: the divisor '(unsigned int)positive(x)' of '10 / (unsigned int)positive(x)' ('unsigned int') is not shown to be nonzero")" \
        "$(undefined 139:12 doubled "signed overflow: '((int)positive(x) + 1) * y' on the signed type 'int' is not shown to stay within 'int'")"
done

echo 'effects in conditions, false claims through bool values and bit-field names out of range are refused'
