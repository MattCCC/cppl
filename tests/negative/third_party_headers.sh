#!/usr/bin/env bash
# SPEC: CLASS-016, CLASS-017, CLASS-020, CONSTRUCT-112, ERASE-019, EXPR-002,
# STDMODEL-001
# TRUST.md TCB-DISPATCH-002, TCB-AGGREGATE-004, TCB-LIB-020, TCB-SOURCE-010
#
# A third party's header is not the implementation's, whatever way it is found.
#
# What the standard library declares is trusted in many places: that none of its
# templates overrides a function of the program, that its destructions write
# nothing of the caller's, that instantiating it changes nothing the program can
# ask. `-isystem` and `#pragma GCC system_header` turn off warnings for a header
# and say nothing of who wrote it, and a third party may specialize templates of
# `std` for types of its own ([namespace.std]). Each program below is false when
# run, because of what such a header declares; each is refused for that reason,
# in the same words, with the header an ordinary one, found by `-isystem`, and
# marked by the pragma. The accepted half, `fixtures/third_party_headers.cpp`,
# uses what the library declares for itself in the same places, is verified in
# all three ways, and prints what its contracts say.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
HEADERS="$FIXTURES/third_party"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/third_party_headers.XXXXXX")

# compile <way> <file> <output>: with the headers found in one of the three ways.
compile() {
    local way="$1" file="$2" output="$3"
    case "$way" in
        ordinary) set -- -I "$HEADERS" ;;
        isystem) set -- -isystem "$HEADERS" ;;
        pragma) set -- -I "$HEADERS" -DCPPL_FIXTURE_SYSTEM_HEADER ;;
        *)
            echo "unknown way '$way'" >&2
            return 2
            ;;
    esac
    "$CPPL" -std=c++20 --cppl-trust-report "$@" "$file" -o "$output" > "$output.log" 2>&1
}

# refuse <name> <diagnostic>...: refused in all three ways, for these reasons and
# no other, with nothing written and nothing described as proven.
refuse() {
    local name="$1" way log diagnostic
    shift
    for way in ordinary isystem pragma; do
        log="$run/$name.$way.log"
        if compile "$way" "$FIXTURES/negative/$name.cpp" "$run/$name.$way"; then
            echo "$name was accepted ($way)" >&2
            exit 1
        fi
        if [ -e "$run/$name.$way" ] || grep -qE "PROVEN|C\+\+L Trust Report" "$log"; then
            echo "$name was described as proven ($way)" >&2
            cat "$log" >&2
            exit 1
        fi
        for diagnostic in "$@"; do
            if ! grep -qF "$diagnostic" "$log"; then
                echo "$name did not fail for the stated reason ($way): $diagnostic" >&2
                cat "$log" >&2
                exit 1
            fi
        done
        if [ "$(grep -c 'error \[' "$log")" -ne "$#" ]; then
            echo "$name did not fail for the stated reasons alone ($way)" >&2
            cat "$log" >&2
            exit 1
        fi
    done
}

body="has a body this implementation cannot state as a value:"
instantiates="error [unsupported-semantics]: proof-only text may instantiate"

# An override in a class template, and two destructors that override a verified one.
refuse third_party_mixin \
    "third_party_mixin.cpp:20:19: error [unsupported-semantics]: verified function 'f' $body 'library::Wrapped', a class template or a class of one, derives from a base and declares a member 'kind', so a specialization of it may override 'Base::kind'"
refuse third_party_destructor \
    "destructor.hpp:22:5: error [unsupported-semantics]: 'library::Loud::~Loud' overrides verified function 'library::Base::~Base' and is not verified" \
    "destructor.hpp:33:8: error [unsupported-semantics]: 'library::Wide::~Wide' overrides verified function 'library::Base::~Base' and is not verified"

# Specializations of the library's own templates: the tuple protocol, a deleter.
refuse third_party_tuple_protocol \
    "third_party_tuple_protocol.cpp:14:19: error [unsupported-semantics]: verified function 'f' $body structured binding '[x, y]' is not modeled: this program specializes 'std::tuple_size'"
refuse third_party_deleter \
    "third_party_deleter.cpp:9:19: error [unsupported-semantics]: verified function 'full' $body parameter 'owner' is passed by value, and destroying its type 'std::unique_ptr<library::Tracked>' may run a destructor the program provides" \
    "third_party_deleter.cpp:15:19: error [unsupported-semantics]: verified function 'partial' $body parameter 'owner' is passed by value, and destroying its type 'std::unique_ptr<library::Kept<unsigned int>>' may run a destructor the program provides"

# Specializations of classes the library has models of.
impure="it calls a function that is not declared pure, so its value is not a mathematical function of its arguments:"
refuse third_party_models \
    "third_party_models.cpp:6:15: error [unsupported-semantics]: verified function 'full' $body $impure 'std::optional::optional'" \
    "third_party_models.cpp:13:15: error [unsupported-semantics]: verified function 'partial' $body $impure 'std::optional::optional'" \
    "third_party_models.cpp:20:22: error [unsupported-semantics]: verified function 'sized' $body $impure 'std::array::size'"

# Templates that define a friend where they are instantiated: a candidate of an
# operator, a member of a class outside every namespace, a specialization of a
# template of the library's, whose inline namespace the message may name, and a
# friend that such a specialization defines, which is a member of `std`.
refuse third_party_friend_operator \
    "third_party_friend_operator.cpp:10:14: $instantiates 'library::operator==', a template declared outside the standard library that overload resolution for 'operator==' considers"
refuse third_party_friend_member \
    "third_party_friend_member.cpp:10:20: $instantiates 'Tools::Inner', a member template of 'Tools'"
refuse third_party_friend_hash \
    "::hash', of which a partial specialization is declared outside the standard library, where the program run does not"
refuse third_party_friend_hidden \
    "third_party_friend_hidden.cpp:10:53: $instantiates 'std::less<library::Kept<unsigned int>>', a specialization of 'std::" \
    "::width', a friend a template declared outside the standard library defines, where the program run does not"

# A verified function that writes what it is handed, beside a read of it.
refuse third_party_counter \
    "third_party_counter.cpp:7:19: error [unsupported-semantics]: verified function 'f' $body a side effect inside this expression writes storage the same expression also reads or writes"

for way in ordinary isystem pragma; do
    if ! compile "$way" "$FIXTURES/third_party_headers.cpp" "$run/accepted.$way"; then
        echo "third_party_headers was refused ($way)" >&2
        cat "$run/accepted.$way.log" >&2
        exit 1
    fi
    printed=$("$run/accepted.$way")
    if [ "$printed" != "4 1 1 5 4 1 0" ]; then
        echo "third_party_headers printed '$printed' ($way)" >&2
        exit 1
    fi
done
