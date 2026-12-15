#!/usr/bin/env bash
# SPEC: CONTRACT-012, CLASS-005, CLASS-015, STMT-008
#
# A local of a class with a destructor initialized from a braced functional
# cast, and one declared by a labelled statement, attacked (SPEC.md
# CONTRACT-012, CLASS-005, CLASS-015, STMT-008).
# `fixtures/negative/destructor_casts_adv_claims.cpp` initializes locals from
# casts by `=`, `auto`, parentheses and direct initialization, from an empty
# list over a default member initializer, from member lists and an array
# member holding a 1 and from a conditional member, destroys a loop body's
# lock at `break`, and destroys labelled locks holding 1 at an inner return,
# under two labels, at a nested block's end, at a `break` and from a cast:
# each destructor's precondition is refused where it runs.
# `fixtures/negative/destructor_casts_adv_refused.cpp` puts the cast where a
# temporary would be destroyed or copied -- a member read, a discarded
# expression, an assignment, a comma, a conditional, a `const` reference, a
# nested cast, a copy, an init-statement and a returned list -- and each is
# refused by name; a member of an outer aggregate, destroyed with it while it
# holds 1, is refused where the aggregate ends. In C++14, where the local is copied
# from a temporary, `fixtures/negative/destructor_casts_adv_cxx14.cpp` is
# refused by name, its true claims with its false ones. None writes a program
# or is described as proven. The true counterparts are proven and run by
# `e2e/destructor_casts_adversarial.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/destructor-casts-adversarial.XXXXXX")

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


# owed <line:column> <function> <destructor>: the destructor's precondition is
# not proven where it runs.
owed() {
    echo "destructor_casts_adv_claims.cpp:$1: error [kernel-rejection]: call-site precondition for '$2 -> $3' is not proven"
}

# unmodeled <fixture> <line:column> <function> <reason>: refused by name.
unmodeled() {
    echo "$1.cpp:$2: error [unsupported-semantics]: verified function '$3' has a body this implementation cannot state as a value: $4"
}

refused=destructor_casts_adv_refused
undecomposed="'Lock' is not decomposed: it or a base of it has a user-provided destructor, which runs where an object's lifetime ends and is modeled only where it is verified and the object is a local a block declares (SPEC.md CLASS-005, CLASS-015)"
for standard in c++17 c++20; do
    # SPEC: CONTRACT-012, CLASS-005, STMT-008
    # Each destructor runs where its precondition is not established.
    refuse destructor_casts_adv_claims "$standard" \
        "$(owed 53:5 held_one Lock::~Lock)" \
        "$(owed 60:5 auto_temp Lock::~Lock)" \
        "$(owed 67:5 parens Lock::~Lock)" \
        "$(owed 74:5 direct_paren Lock::~Lock)" \
        "$(owed 81:5 defaulted Pinned::~Pinned)" \
        "$(owed 88:5 second Pair::~Pair)" \
        "$(owed 95:5 multi Multi::~Multi)" \
        "$(owed 102:5 chosen Lock::~Lock)" \
        "$(owed 117:13 broken Lock::~Lock)" \
        "$(owed 131:9 held_at_return Lock::~Lock)" \
        "$(owed 143:5 stacked Lock::~Lock)" \
        "$(owed 151:14 nested Lock::~Lock)" \
        "$(owed 169:13 looped Lock::~Lock)" \
        "$(owed 181:5 cast_labelled Lock::~Lock)"

    # SPEC: CLASS-005, CLASS-015
    # A cast anywhere but a local's initializer is refused by name, and one
    # given to a member of a local leaves the member's destructor owed.
    refuse destructor_casts_adv_refused "$standard" \
        "$(unmodeled "$refused" 27:19 temp_member "$undecomposed")" \
        "$(unmodeled "$refused" 34:19 temp_statement "only if/else, while and for loops, blocks, local declarations, assignments, and return statements are modeled; found 'UnexposedExpr'")" \
        "$(unmodeled "$refused" 41:19 assign_temp "'argument' has type 'Lock', which is not modeled: it or a base of it has a user-provided destructor, which runs where an object's lifetime ends and is modeled only where it is verified and the object is a local a block declares (SPEC.md CLASS-005, CLASS-015)")" \
        "$(unmodeled "$refused" 50:19 comma_temp "a comma operator inside an expression whose value is of a type other than an integer, 'bool' or an enumeration is not modeled")" \
        "$(unmodeled "$refused" 57:19 cond_temp "initializing 'lock' from a conditional expression choosing between two values of type 'Lock' is not modeled")" \
        "$(unmodeled "$refused" 64:19 const_ref "local 'r' has type 'const Lock', which is not modeled")" \
        "$(unmodeled "$refused" 71:19 nested "$undecomposed")" \
        "$(unmodeled "$refused" 79:19 copied "copying 'Lock' is not modeled: only a record or an array whose members are all modeled is copied or moved in a verified body")" \
        "$(unmodeled "$refused" 88:19 in_init "local 'lock' is declared where its lifetime does not end with a block: the destructor 'Lock::~Lock' runs where it ends, which is modeled only for a local a statement of a block declares (SPEC.md CLASS-005)")" \
        "$refused.cpp:101:5: error [kernel-rejection]: call-site precondition for 'outer -> Lock::~Lock' is not proven" \
        "$(unmodeled "$refused" 104:15 make "a braced list of 'Lock' forms an object of a type not modeled here: it or a base of it has a user-provided destructor, which runs where an object's lifetime ends and is modeled only where it is verified and the object is a local a block declares (SPEC.md CLASS-005, CLASS-015)")" \
        "$(unmodeled "$refused" 110:19 use_make "'lock.held' is not a member of the value initializing 'lock' this implementation can state")"
done

# SPEC: CLASS-005, CLASS-015
# Before C++17 the local is copied from a temporary, and every cast is refused.
unresolved='call does not resolve to an ordinary function'
refuse destructor_casts_adv_cxx14 c++14 \
    "$(unmodeled destructor_casts_adv_cxx14 19:19 held_one "$unresolved")" \
    "$(unmodeled destructor_casts_adv_cxx14 26:19 reset_after "$unresolved")" \
    "$(unmodeled destructor_casts_adv_cxx14 34:19 listed "$unresolved")" \
    "$(unmodeled destructor_casts_adv_cxx14 41:19 auto_temp "$unresolved")" \
    "$(unmodeled destructor_casts_adv_cxx14 48:19 parens "$unresolved")" \
    "$(unmodeled destructor_casts_adv_cxx14 55:19 direct_paren "$unresolved")" \
    "$(unmodeled destructor_casts_adv_cxx14 62:19 cond_temp "$unresolved")" \
    "$(unmodeled destructor_casts_adv_cxx14 69:19 nested "$unresolved")"

echo 'destructors run past their preconditions and casts destroyed where nothing models it are refused'
