#!/usr/bin/env bash
# SPEC: BIND-001, BIND-003, BIND-004, BIND-005, BIND-006, BIND-008
# TRUST.md TCB-BIND-001, TCB-BIND-003, TCB-BIND-004
#
# Every way a link must not rely on a record of another unit (RFC 0032
# CLI-030), on objects. The units are `fixtures/link_binding/`, which
# tests/e2e/link_binding.sh shows linking. Each refusal below is paired with
# the intact link it differs from in one thing, accepted, and each refused link
# writes no program. In c++17, c++20 and c++23:
#
#   - an object rebuilt since its interface was written, another object in its
#     place, the object replaced on disk after binding, and the object not
#     linked: no input is the object the interface is bound to;
#   - a missing binding: a unit's claims rest on a record no imported
#     interface binds to an input of the link;
#   - a record bound to a symbol its object does not define, or defines only
#     weakly;
#   - a tampered interface;
#   - another input defining a bound symbol, which the native linker accepts;
#   - inputs the link cannot see or read: a response file, a file that is not
#     a native object;
#   - an interface a command cannot bind: one that writes no object, or links
#     what it compiles;
#   - a record bound to a symbol other than the one a call links to, refused
#     where it would be used.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/link-binding-refused.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

sha256() {
    if command -v sha256sum > /dev/null 2>&1; then
        sha256sum | cut -d' ' -f1
    else
        shasum -a 256 | cut -d' ' -f1
    fi
}

# reseal <interface> <output> <sed expression>: the interface with its content
# edited and its checksum recomputed, as an edit that knows the format leaves
# it, so what is decided is the edited field alone.
reseal() {
    sed '$d' "$1" | sed "$3" > "$2.body"
    cmp -s <(sed '$d' "$1") "$2.body" && fail "the edit $3 changed nothing"
    { cat "$2.body"; printf 'checksum %s\n' "$(sha256 < "$2.body")"; } > "$2"
}

imports=(--cppl-import-interface=bounded.cppli --cppl-import-interface=relay.cppli
    --cppl-import-interface=client.cppli)

# refused <name> <pattern> <cppl arguments...>: the command fails, writes no
# <name> program, and says why, matching <pattern>.
refused() {
    local name="$1" pattern="$2"
    shift 2
    if "$CPPL" "$@" -o "$name" > "$name.out" 2> "$name.err"; then
        fail "accepted what must be refused: $name"
    fi
    [ ! -e "$name" ] || fail "$name was written"
    grep -Eq -- "$pattern" "$name.err" || { cat "$name.err" >&2; fail "$name was refused, but not because: $pattern"; }
}

in_standard() {
    local standard="$1" spelled
    # The standard as a pattern matches its own name.
    spelled=${standard//+/\\+}
    mkdir "$run/$standard"
    cp "$FIXTURES"/link_binding/* "$run/$standard/"
    cd "$run/$standard"
    "$CPPL" "-std=$standard" -c bounded.cpp -o bounded.o --cppl-emit-interface=bounded.cppli
    "$CPPL" "-std=$standard" -c relay.cpp -o relay.o --cppl-import-interface=bounded.cppli \
        --cppl-emit-interface=relay.cppli
    "$CPPL" "-std=$standard" -c client.cpp -o client.o --cppl-import-interface=bounded.cppli \
        --cppl-import-interface=relay.cppli --cppl-emit-interface=client.cppli
    "$CLANG" "-std=$standard" -c impostor.cpp -o impostor.o
    "$CLANG" "-std=$standard" -c interposer.cpp -o interposer.o

    # The intact link, accepted.
    "$CPPL" client.o relay.o bounded.o -o intact "${imports[@]}"
    ./intact || fail "the intact program did not run ($standard)"

    # SPEC: BIND-004 -- the object bounded's records are bound to, rebuilt,
    # replaced or absent: no input of the link is that object.
    local unbound="is bound to the object '[^']*/$spelled/bounded\\.o' \\([0-9a-f]{16}\\), and no input of this link is that object: it was rebuilt, replaced or not linked"
    mkdir rebuilt
    "$CPPL" "-std=$standard" -O1 -c bounded.cpp -o rebuilt/bounded.o
    cmp -s bounded.o rebuilt/bounded.o && fail "the rebuilt object is the same object, so this shows nothing"
    refused rebuilt_link "$unbound" client.o relay.o rebuilt/bounded.o "${imports[@]}"
    refused impostor_link "$unbound" client.o relay.o impostor.o "${imports[@]}"
    refused unlinked "$unbound" client.o relay.o "${imports[@]}"
    mkdir swapped
    cp bounded.cppli client.cppli relay.cppli client.o relay.o swapped/
    cp impostor.o swapped/bounded.o
    (
        cd swapped
        refused swapped_link "$unbound" client.o relay.o bounded.o "${imports[@]}"
    )
    # The native linker takes each of them; only the binding refuses.
    "$CLANG" client.o relay.o impostor.o -o impostor-native

    # SPEC: BIND-004 -- the claims of relay and client rest on bounded_add,
    # and no imported interface binds that record.
    refused missing_binding "the claims of 'relay\\.cppli' rest on the record of 'c:@F@bounded_add#i#i#', entry [0-9a-f]{16}, and no interface this link imports binds that record to an input it links" \
        client.o relay.o bounded.o --cppl-import-interface=relay.cppli --cppl-import-interface=client.cppli
    refused missing_relay "the claims of 'client\\.cppli' rest on the record of 'c:@F@relay#i#'" \
        client.o relay.o bounded.o --cppl-import-interface=bounded.cppli --cppl-import-interface=client.cppli

    # SPEC: BIND-005 -- a record bound to a symbol its object does not define.
    reseal bounded.cppli undefined.cppli 's/^linkage _Z11bounded_addjj$/linkage _Z11bounded_subjj/'
    refused undefined_symbol "the record of 'bounded_add' in 'undefined\\.cppli' is bound to the symbol '_Z11bounded_subjj', which 'bounded\\.o' does not define" \
        client.o relay.o bounded.o --cppl-import-interface=undefined.cppli --cppl-import-interface=relay.cppli \
        --cppl-import-interface=client.cppli

    # SPEC: BIND-005 -- a record bound to a symbol its object defines only
    # weakly, as it defines the inline capped: the link may keep another
    # definition.
    reseal bounded.cppli weakly.cppli 's/^linkage _Z5halvej$/linkage _Z6cappedj/'
    refused weak_symbol "the record of 'halve' in 'weakly\\.cppli' is bound to the symbol '_Z6cappedj', which 'bounded\\.o' defines only as a definition another may replace" \
        client.o relay.o bounded.o --cppl-import-interface=weakly.cppli --cppl-import-interface=relay.cppli \
        --cppl-import-interface=client.cppli

    # SPEC: BIND-001 -- an interface edited without its checksum.
    sed 's/^linkage _Z5halvej$/linkage _Z5halvei/' bounded.cppli > tampered.cppli
    cmp -s bounded.cppli tampered.cppli && fail "the tampering changed nothing"
    refused tampered "cannot use verification interface 'tampered\\.cppli': it is corrupt: its checksum does not match its content" \
        client.o relay.o bounded.o --cppl-import-interface=tampered.cppli --cppl-import-interface=relay.cppli \
        --cppl-import-interface=client.cppli

    # SPEC: BIND-006 -- another input defines bounded_add, weakly, which the
    # native linker accepts, and the program may be bound to either.
    "$CLANG" client.o relay.o bounded.o interposer.o -o interposed-native
    refused interposed "the record of 'bounded_add' in 'bounded\\.cppli' is bound to the symbol '_Z11bounded_addjj' of 'bounded\\.o', and 'interposer\\.o' defines it too, so the link may bind it there" \
        client.o relay.o bounded.o interposer.o "${imports[@]}"

    # SPEC: BIND-008 -- what the link cannot see or read is not bound to.
    printf '%s\n' bounded.o > inputs.rsp
    refused response_file "reads arguments from the response file '@inputs\\.rsp'" client.o relay.o @inputs.rsp \
        "${imports[@]}"
    printf 'not an object\n' > notes.txt
    refused unreadable_input "the input 'notes\\.txt' of this link cannot be checked" client.o relay.o bounded.o \
        notes.txt "${imports[@]}"

    # SPEC: BIND-001 -- an interface is written only for a compile that writes
    # the object it binds.
    refused assembly "'--cppl-emit-interface' binds each record to the object this command writes, and this command writes no object: it stops at '-S'" \
        "-std=$standard" -S bounded.cpp --cppl-emit-interface=assembly.cppli
    [ ! -e assembly.cppli ] || fail "an interface was written for assembly"
    refused compiled_and_linked "'--cppl-emit-interface' binds each record to the object this command writes, and this command links what it compiles" \
        "-std=$standard" bounded.cpp client.o relay.o --cppl-emit-interface=linked.cppli
    [ ! -e linked.cppli ] || fail "an interface was written for a compile and link"
    if "$CPPL" "-std=$standard" -c bounded.cpp --output=joined.o --cppl-emit-interface=joined.cppli 2> joined.err; then
        fail "accepted an object named in a spelling the binding does not read"
    fi
    grep -Fq "this command names its output as '--output=joined.o'; name the object as '-o <file>'" joined.err ||
        { cat joined.err >&2; fail "the joined output was refused, but not because of its spelling"; }

    # SPEC: BIND-003 -- a record bound to another symbol than the one a call
    # from the consumer links to is not that function's, wherever it is used.
    reseal bounded.cppli elsewhere.cppli 's/^linkage _Z5halvej$/linkage _Z5halvei/'
    if "$CPPL" "-std=$standard" -c client.cpp -o elsewhere.o --cppl-import-interface=elsewhere.cppli \
        --cppl-import-interface=relay.cppli 2> elsewhere.err; then
        fail "a record bound to another symbol was used"
    fi
    grep -Fq "'elsewhere.cppli' binds the contract of 'halve' to the symbol '_Z5halvei', and a call from this translation unit is linked to '_Z5halvej'" elsewhere.err ||
        { cat elsewhere.err >&2; fail "the record of another symbol was refused, but not because of its symbol"; }
}

cases_begin "$run/cases"
for standard in c++17 c++20 c++23; do
    case_run in_standard "$standard"
done
cases_end
echo "no link relies on a record it does not link the implementation of"
