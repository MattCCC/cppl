#!/usr/bin/env bash
# SPEC: CLASS-003, CLASS-012, CLASS-015, CONSTRUCT-056, CONSTRUCT-061, ARITH-006
#
# Explicit object parameters, static operators, static members called through
# an object and trailing return types, attacked in C++23 (SPEC.md CLASS-003,
# CLASS-012, CLASS-015, CONSTRUCT-056, CONSTRUCT-061).
# `fixtures/negative/member_forms_adv_objects.cpp` calls static members through
# objects C++ evaluates and discards -- a call that writes, a temporary of a
# class with data, a comma expression, an element its subscript increments,
# `*p` and `p->` of pointers nothing shows readable -- and an explicit object
# through `std::move`: each is refused by name. A by-value explicit object
# through a temporary, claimed to drain another local, is refused as false.
# `fixtures/negative/member_forms_adv_claims.cpp` claims one step past what a
# by-value, reference, `const` or implicit object, an unsafe block writing
# through one, a static member and a trailing return type give, and each claim
# is refused. `fixtures/negative/member_forms_adv_deduced.cpp` declares explicit
# objects of deduced type, refused by name;
# `fixtures/negative/member_forms_adv_decltype.cpp` writes trailing `decltype`
# types read as the `int` C++ gives, with claims past it refused, and
# `fixtures/negative/member_forms_adv_refined.cpp` the same spellings in a unit
# that declares a refinement, refused by name. None writes a program or is
# described as proven. The true counterparts are proven and run by
# `e2e/member_forms_adversarial.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/member-forms-adversarial.XXXXXX")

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
    echo "member_forms_adv_objects.cpp:$1: error [unsupported-semantics]: verified function '$2' has a body this implementation cannot state as a value: $3"
}

# discarded <line:column> <function> <static member>: the object a static call
# names it through is evaluated and discarded, which is not modeled.
discarded() {
    unmodeled "$1" "$2" "'$3' is a static member function, and C++ evaluates the object this call names it through and discards it; that object is not a parameter, a variable that is not thread-local, a member of one named with '.', the implicit object or a temporary of an empty class, whose evaluation does nothing, so what evaluating it does is not modeled"
}

# path <file> <kind> <line:column> <function>: the only return path is refused.
path() {
    echo "$1.cpp:$3: error [$2]: return path '$4 path 1' does not satisfy its contract"
}

# claim <line:column> <function>: the contract is refused.
claim() {
    echo "member_forms_adv_claims.cpp:$1: error [proof-failure]: verified function '$2' does not satisfy its contract"
}

# spelled <line:column> <type>: a `decltype` that may name a refinement.
spelled() {
    echo "member_forms_adv_refined.cpp:$1: error [unsupported-semantics]: a type written as '$2', which may name a refinement through a spelling this implementation does not follow; write the refinement or its base type directly"
}

claims=member_forms_adv_claims
decltypes=member_forms_adv_decltype
deduced='error [unsupported-semantics]: a verified member function whose explicit object parameter has a deduced type is not verified by this implementation'
standard=c++23

# SPEC: CLASS-012, CLASS-015, CONSTRUCT-061
# An object a static call evaluates is refused unless its evaluation does
# nothing; an explicit object through `std::move` is refused, and one through
# a temporary leaves another local as it was.
refuse member_forms_adv_objects "$standard" \
    "$(unmodeled 63:16 pick "a braced list of 'Twice' is a value only where it initializes a local, is returned, is assigned, or is passed for a parameter taken by value or by const reference of a call evaluated wherever its statement is")" \
    "$(discarded 79:19 picked 'Twice::operator()')" \
    "$(discarded 88:19 tooled 'Tool::scale')" \
    "$(discarded 97:19 data_object 'Tool::scale')" \
    "$(unmodeled 104:19 comma_object "local 't' has type 'Twice', which is not modeled")" \
    "$(unmodeled 114:19 subscript_effect "local 's' has type 'Successor', which is not modeled")" \
    "$(unmodeled 124:19 indexed_object "local 'ts' of type 'Twice[2]' leaves out 'ts[0]', whose members are not ones this implementation initializes there")" \
    "$(unmodeled 134:19 through_null "reading 'p' requires 'readable(p)', which was not established; 'p != nullptr' does not imply it")" \
    "$(unmodeled 141:19 through_arrow 'dereferencing this expression requires a pointer whose storage this implementation can identify')" \
    "$(path member_forms_adv_objects kernel-rejection 153:12 temp_drain)" \
    "$(unmodeled 156:19 taken 'a mutating call requires a sequenced statement, initializer or assignment')"

# SPEC: CLASS-003, CLASS-012, CONSTRUCT-056
# Each claim is one step past what the object, the block or the type gives.
refuse member_forms_adv_claims "$standard" \
    "$(path "$claims" kernel-rejection 50:6 Counter::absorb)" \
    "$(path "$claims" kernel-rejection 57:6 Counter::absorb_implicit)" \
    "member_forms_adv_claims.cpp:106:18: error [kernel-rejection]: this value is not shown to satisfy refinement type 'Positive'" \
    "$(claim 107:21 Holder::leak)" \
    "$(path "$claims" kernel-rejection 122:9 Box::small)" \
    "$(path "$claims" kernel-rejection 128:9 Box::narrow)" \
    "$(path "$claims" kernel-rejection 134:9 Box::sum)" \
    "$(claim 140:16 Box::twice)" \
    "$(path "$claims" kernel-rejection 149:12 drained_wrong)" \
    "$(path "$claims" kernel-rejection 158:12 through_pointer)" \
    "$(path "$claims" proof-failure 167:14 self_absorb)" \
    "$(path "$claims" proof-failure 176:14 self_absorb_implicit)" \
    "$(path "$claims" kernel-rejection 186:14 bumped)" \
    "$(path "$claims" kernel-rejection 195:12 peeked)" \
    "$(path "$claims" kernel-rejection 203:12 looked)" \
    "$(path "$claims" kernel-rejection 211:12 looked_implicit)" \
    "$(path "$claims" kernel-rejection 219:12 operated)" \
    "$(claim 227:12 member_static)"

# SPEC: CLASS-003
# An explicit object of a deduced type is refused where it is declared.
refuse member_forms_adv_deduced "$standard" \
    "member_forms_adv_deduced.cpp:12:34: $deduced" \
    "member_forms_adv_deduced.cpp:19:29: $deduced"

# SPEC: CONSTRUCT-056, ARITH-006
# A trailing `decltype` is the type C++ gives it.
refuse member_forms_adv_decltype "$standard" \
    "member_forms_adv_decltype.cpp:18:16: error [kernel-rejection]: an operation in verified function 'Box::product' is not shown to have defined behavior: signed overflow: '(int)this->v#0 * (int)w#1' on the signed type 'int' is not shown to stay within 'int'" \
    "$(path "$decltypes" kernel-rejection 18:9 Box::product)" \
    "$(path "$decltypes" kernel-rejection 24:9 Box::sum)" \
    "$(path "$decltypes" kernel-rejection 31:12 add)"

# SPEC: CONSTRUCT-056
# Where a refinement is declared, a trailing `decltype` is refused by name.
refuse member_forms_adv_refined "$standard" \
    "$(spelled 14:19 'decltype(this->v + w)')" \
    "$(spelled 15:87 'decltype(v + w)')" \
    "$(spelled 28:15 'decltype(a + b)')" \
    "$(spelled 29:112 'decltype(a + b)')"

echo 'objects static calls discard, false claims through member forms and unfollowed member types are refused'
