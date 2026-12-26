#!/usr/bin/env bash
# SPEC: BIND-004, BIND-005, BIND-006, BIND-008
# TRUST.md TCB-BIND-001, TCB-BIND-003, TCB-BIND-004
#
# Every way a command that compiles and links in one step must not rely on a
# record it imports (RFC 0032 CLI-030). `client.cpp` of
# `fixtures/link_binding/`, whose claims rest on bounded's and relay's records,
# is compiled each time, and each command differs in one thing from the intact
# one, accepted. Each refused command writes no program, no trust report, and
# never says its reliance was validated. In c++17, c++20, c++23 and c++26:
#
#   - an object rebuilt since its interface was written, another in its place,
#     and the object not linked;
#   - another input defining a bound symbol: an object, and a source the same
#     command compiles;
#   - an input that is no native object, and a response file;
#   - each of those with side files asked for, an object saved over another file
#     of the command, an output in another spelling, and an option that has the
#     compile write a file beside an object the command
#     does not keep.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"
# shellcheck source=../support/native_symbols.sh
source "$(dirname "$0")/../support/native_symbols.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/one-step-link-refused.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

imports=(--cppl-import-interface=bounded.cppli --cppl-import-interface=relay.cppli)

# refused <name> <pattern> <cppl arguments...>: the command fails, writes
# neither <name>.bin nor a report, and says why, matching <pattern>.
refused() {
    local name="$1" pattern="$2"
    shift 2
    if "$CPPL" "$@" "${imports[@]}" -o "$name.bin" --cppl-trust-report "--cppl-emit-trust-report=$name.json" \
        > "$name.out" 2> "$name.err"; then
        fail "accepted what must be refused: $name"
    fi
    [ ! -e "$name.bin" ] || fail "$name.bin was written"
    [ ! -e "$name.json" ] || fail "a trust report was written for $name"
    ! grep -q 'Implementation binding: *validated' "$name.out" || fail "$name was reported validated"
    grep -Eq -- "$pattern" "$name.err" || { cat "$name.err" >&2; fail "$name was refused, but not because: $pattern"; }
}

in_standard() {
    local standard="$1" spelled bounded_add
    # The standard as a pattern matches its own name.
    spelled=${standard//+/\\+}
    bounded_add=$(native_symbol bounded_add)
    mkdir "$run/$standard"
    cp "$FIXTURES"/link_binding/* "$run/$standard/"
    cd "$run/$standard"
    "$CPPL" "-std=$standard" -c bounded.cpp -o bounded.o --cppl-emit-interface=bounded.cppli
    "$CPPL" "-std=$standard" -c relay.cpp -o relay.o --cppl-import-interface=bounded.cppli \
        --cppl-emit-interface=relay.cppli
    "$CLANG" "-std=$standard" -c impostor.cpp -o impostor.o
    "$CLANG" "-std=$standard" -c interposer.cpp -o interposer.o

    # The intact command, accepted.
    "$CPPL" "-std=$standard" client.cpp relay.o bounded.o -o intact.bin "${imports[@]}"
    ./intact.bin || fail "the intact program did not run ($standard)"

    refused wrap "cannot validate implementation binding with linker argument '--wrap'" \
        "-std=$standard" client.cpp relay.o bounded.o -Xlinker --wrap -Xlinker "$bounded_add"
    if [ "$native_host" != windows ]; then
        refused override "replaceable symbol '$(native_pattern "$(native_symbol capped)")' of 'bounded\.o'.*'capped_override\.cpp'" \
            "-std=$standard" -DREPLACE_CAPPED capped_override.cpp relay.o bounded.o
        # Also check a weak body compiled here. The imported interface
        # for this link describes only an unrelated object.
        "$CPPL" "-std=$standard" -c replaceable.cpp -o unrelated.o --cppl-emit-interface=unrelated.cppli
        (
            imports=(--cppl-import-interface=unrelated.cppli)
            refused compiled_override "replaceable symbol '$(native_pattern "$(native_symbol capped)")' of 'bounded\.cpp'.*'capped_override\.cpp'" \
                "-std=$standard" -DREPLACE_CAPPED bounded.cpp capped_override.cpp unrelated.o
        )
    fi

    # SPEC: BIND-004 -- no input is the object bounded's records are bound to.
    local unbound="is bound to the object '[^']*/$spelled/bounded\\.o' \\([0-9a-f]{16}\\), and no input of this link is that object: it was rebuilt, replaced or not linked"
    mkdir rebuilt
    "$CPPL" "-std=$standard" -O1 -c bounded.cpp -o rebuilt/bounded.o
    cmp -s bounded.o rebuilt/bounded.o && fail "the rebuilt object is the same object, so this shows nothing"
    refused rebuilt_object "$unbound" "-std=$standard" client.cpp relay.o rebuilt/bounded.o
    refused impostor "$unbound" "-std=$standard" client.cpp relay.o impostor.o
    refused verbose_impostor "$unbound" "-std=$standard" -v client.cpp relay.o impostor.o
    refused unlinked "$unbound" "-std=$standard" client.cpp relay.o

    # SPEC: BIND-006 -- another input defines bounded_add, weakly, which the
    # native linker accepts: an object, and a source this command compiles,
    # named as it was given.
    local taken="the record of 'bounded_add' in 'bounded\\.cppli' is bound to the symbol '$(native_pattern "$bounded_add")' of 'bounded\\.o', and"
    refused interposed "$taken 'interposer\\.o' defines it too, so the link may bind it there" \
        "-std=$standard" client.cpp relay.o bounded.o interposer.o
    refused interposed_source "$taken 'interposer\\.cpp' defines it too, so the link may bind it there" \
        "-std=$standard" client.cpp relay.o bounded.o interposer.cpp

    # SPEC: BIND-008 -- what the command cannot see or read is not bound to.
    printf 'not an object\n' > notes.txt
    refused unreadable_input "the input 'notes\\.txt' of this link cannot be checked" \
        "-std=$standard" client.cpp relay.o bounded.o notes.txt
    printf '%s\n' bounded.o > inputs.rsp
    refused response_file "links what it compiles and reads arguments from the response file '@inputs\\.rsp'" \
        "-std=$standard" client.cpp relay.o @inputs.rsp

    # A command that writes side files validates its link all the same.
    refused covered_impostor "$unbound" "-std=$standard" --coverage client.cpp relay.o impostor.o
    refused saved_impostor "$unbound" "-std=$standard" -save-temps client.cpp relay.o impostor.o

    # A file beside an object the command does not keep would be lost.
    refused statistics "'-save-stats=obj' writes a file beside an object, and this command keeps the objects it compiles only until it has checked and linked them" \
        "-std=$standard" -save-stats=obj client.cpp relay.o bounded.o

    # An object saved over another input, the one bounded's records are bound
    # to or another source's, is refused before anything is written.
    local digest
    digest=$(cksum < bounded.o)
    refused saved_over_input "'-save-temps' keeps the object of 'bounded\\.cpp' as 'bounded\\.o', and 'bounded\\.o' is named or kept there too" \
        "-std=$standard" -save-temps client.cpp bounded.cpp relay.o bounded.o
    [ "$(cksum < bounded.o)" = "$digest" ] || fail "a refused command replaced bounded.o"
    mkdir -p other
    cp interposer.cpp other/client.cpp
    refused saved_twice "'--save-temps=cwd' keeps the object of 'other/client\\.cpp' as 'client\\.o', and 'client\\.cpp' is named or kept there too" \
        "-std=$standard" --save-temps=cwd client.cpp other/client.cpp relay.o bounded.o
    refused saved_unknown "'-save-temps' keeps the object of each source, and 'notes\\.txt' is neither a source nor a native file cppl knows" \
        "-std=$standard" -save-temps client.cpp relay.o bounded.o notes.txt

    # Side files are named after the output, which one spelling names.
    if "$CPPL" "-std=$standard" --coverage client.cpp relay.o bounded.o "${imports[@]}" --output=joined.bin 2> joined.err; then
        fail "accepted side files named after an output in a spelling cppl does not read"
    fi
    grep -Fq "this command names its output as '--output=joined.bin'; name it as '-o <file>'" joined.err ||
        { cat joined.err >&2; fail "the joined output was refused, but not because of its spelling"; }
}

cases_begin "$run/cases"
for standard in c++17 c++20 c++23 c++26; do
    case_run in_standard "$standard"
done
cases_end
echo "no command that compiles and links relies on a record it does not link the implementation of"
