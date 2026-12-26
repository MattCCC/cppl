#!/usr/bin/env bash
# SPEC: BIND-001, BIND-003, BIND-004, BIND-005, BIND-006, BIND-008
# TRUST.md TCB-BIND-001, TCB-BIND-003, TCB-BIND-004
#
# Every way a link must not rely on a record of another unit (RFC 0032
# CLI-030), on objects. The units are `fixtures/link_binding/`, which
# tests/e2e/link_binding.sh shows linking. Each refusal below is paired with
# the intact link it differs from in one thing, accepted, and each refused link
# writes no program. In c++17, c++20, c++23 and c++26:
#
#   - an object rebuilt since its interface was written, another object in its
#     place, the object replaced on disk after binding, and the object not
#     linked: no input is the object the interface is bound to;
#   - such a link beside an option that prints, or with its inputs after `--`;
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
# shellcheck source=../support/native_symbols.sh
source "$(dirname "$0")/../support/native_symbols.sh"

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
# <name>.bin, and says why, matching <pattern>.
refused() {
    local name="$1" pattern="$2"
    shift 2
    if "$CPPL" "$@" -o "$name.bin" > "$name.out" 2> "$name.err"; then
        fail "accepted what must be refused: $name"
    fi
    [ ! -e "$name.bin" ] || fail "$name.bin was written"
    grep -Eq -- "$pattern" "$name.err" || { cat "$name.err" >&2; fail "$name was refused, but not because: $pattern"; }
}

in_standard() {
    local standard="$1" spelled bounded_add bounded_sub halve
    # The standard as a pattern matches its own name.
    spelled=${standard//+/\\+}
    bounded_add=$(native_symbol bounded_add)
    bounded_sub=$(native_symbol bounded_sub)
    halve=$(native_symbol halve)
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
    "$CPPL" client.o relay.o bounded.o -o intact.bin "${imports[@]}"
    ./intact.bin || fail "the intact program did not run ($standard)"

    # BIND-005/006. No record is written for capped itself, but the
    # guarantee recorded for capped_sum relies on the inline body.
    if [ "$native_host" != windows ]; then
        "$CLANG" "-std=$standard" -c capped_override.cpp -o caller.o
        "$CLANG" "-std=$standard" -DREPLACE_CAPPED -c capped_override.cpp -o override.o
        "$CPPL" caller.o bounded.o --cppl-import-interface=bounded.cppli -o caller.bin
        ./caller.bin || fail "the original inline implementation failed"
        local conflict="replaceable symbol '$(native_pattern "$(native_symbol capped)")' of 'bounded\.o'.*'override\.o'"
        refused override "$conflict" override.o bounded.o --cppl-import-interface=bounded.cppli --cppl-trust-report
        refused reverse "$conflict" bounded.o override.o --cppl-import-interface=bounded.cppli
        ! grep -q 'Implementation binding: *validated' override.out || fail "validated the replacement"
    fi

    # BIND-005/008. The same objects are insufficient when the linker can
    # rewrite the symbol a call uses, even without adding a definition.
    local link=(client.o relay.o bounded.o "${imports[@]}")
    "$CPPL" "${link[@]}" "-Wl,-rpath,$PWD" -o with_path.bin
    ./with_path.bin || fail "the program linked with an rpath did not run"
    local unsafe="cannot validate implementation binding with linker argument"
    printf '%s = %s;\n' "$bounded_add" "$bounded_sub" > redirect.ld
    refused wrap "$unsafe '--wrap" "${link[@]}" "-Wl,--wrap=$bounded_add"
    refused defsym "$unsafe '--defsym" "${link[@]}" -Xlinker "--defsym=$bounded_add=$bounded_sub"
    refused mixed "$unsafe '-alias'" "${link[@]}" "-Wl,-rpath,$PWD,-alias,$bounded_sub,$bounded_add"
    refused linked_script "$unsafe '-T'" "${link[@]}" -Wl,-T,redirect.ld
    refused direct_script "$unsafe '-T'" "${link[@]}" -T redirect.ld
    refused joined_script "$unsafe '-Tredirect.ld'" "${link[@]}" -Tredirect.ld
    refused muldefs "$unsafe 'muldefs'" "${link[@]}" -z muldefs
    refused forwarded_file "$unsafe '@redirect.ld'" "${link[@]}" -Wl,@redirect.ld
    refused separated "$unsafe '-rpath'" -Xlinker -rpath "${link[@]}" -Xlinker redirect.ld
    refused for_linker "$unsafe '--wrap" "${link[@]}" --for-linker "--wrap=$bounded_add"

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
    "$CLANG" client.o relay.o impostor.o -o impostor-native.bin

    # SPEC: BIND-004 -- no other argument has such a link go unchecked. `-v`
    # prints beside it, and after `--` an input may be named as an option is.
    refused verbose_link "$unbound" -v client.o relay.o impostor.o "${imports[@]}"
    refused verbose_spelled "$unbound" client.o relay.o impostor.o "${imports[@]}" --verbose
    cp client.o ./-E
    if "$CPPL" "${imports[@]}" -o dashed.bin -- -E relay.o impostor.o > dashed.out 2> dashed.err; then
        fail "accepted an unbound object named after '--'"
    fi
    [ ! -e dashed.bin ] || fail "dashed.bin was written"
    grep -Eq -- "$unbound" dashed.err || { cat dashed.err >&2; fail "the link after '--' was not checked"; }
    # With an option that only asks Clang nothing is checked, and nothing linked.
    local asks
    for asks in -E -M -MM --version '-###' -dumpversion -dumpmachine -print-search-dirs -print-prog-name \
        -print-file-name; do
        "$CPPL" "$asks" client.o relay.o impostor.o "${imports[@]}" -o asked.bin > asked.out 2> asked.err || true
        [ ! -e asked.bin ] || fail "'$asks' had a link go unchecked"
    done

    # SPEC: BIND-004 -- the claims of relay and client rest on bounded_add,
    # and no imported interface binds that record.
    refused missing_binding "the claims of 'relay\\.cppli' rest on the record of 'c:@F@bounded_add#i#i#', entry [0-9a-f]{16}, and no interface this link imports binds that record to an input it links" \
        client.o relay.o bounded.o --cppl-import-interface=relay.cppli --cppl-import-interface=client.cppli
    refused missing_relay "the claims of 'client\\.cppli' rest on the record of 'c:@F@relay#i#'" \
        client.o relay.o bounded.o --cppl-import-interface=bounded.cppli --cppl-import-interface=client.cppli

    # SPEC: BIND-005 -- a record bound to a symbol its object does not define.
    reseal bounded.cppli undefined.cppli "s/^linkage $bounded_add\$/linkage $bounded_sub/"
    refused undefined_symbol "the record of 'bounded_add' in 'undefined\\.cppli' is bound to the symbol '$(native_pattern "$bounded_sub")', which 'bounded\\.o' does not define" \
        client.o relay.o bounded.o --cppl-import-interface=undefined.cppli --cppl-import-interface=relay.cppli \
        --cppl-import-interface=client.cppli

    # SPEC: BIND-005 -- a record bound to a symbol its object defines only
    # weakly: bounded's records bound to interposer.o, which defines
    # bounded_add so, and the link may keep another definition in its place.
    reseal bounded.cppli weakly.cppli "s/$(sha256 < bounded.o)/$(sha256 < interposer.o)/g"
    refused weak_symbol "the record of 'bounded_add' in 'weakly\\.cppli' is bound to the symbol '$(native_pattern "$bounded_add")', which 'interposer\\.o' does not define once, as code" \
        client.o relay.o interposer.o --cppl-import-interface=weakly.cppli --cppl-import-interface=relay.cppli \
        --cppl-import-interface=client.cppli

    # SPEC: BIND-001 -- an interface edited without its checksum.
    sed "s/^linkage $halve\$/linkage $bounded_sub/" bounded.cppli > tampered.cppli
    cmp -s bounded.cppli tampered.cppli && fail "the tampering changed nothing"
    refused tampered "cannot use verification interface 'tampered\\.cppli': it is corrupt: its checksum does not match its content" \
        client.o relay.o bounded.o --cppl-import-interface=tampered.cppli --cppl-import-interface=relay.cppli \
        --cppl-import-interface=client.cppli

    # SPEC: BIND-006 -- another input defines bounded_add, weakly, which the
    # native linker accepts, and the program may be bound to either.
    "$CLANG" client.o relay.o bounded.o interposer.o -o interposed-native.bin
    refused interposed "the record of 'bounded_add' in 'bounded\\.cppli' is bound to the symbol '$(native_pattern "$bounded_add")' of 'bounded\\.o', and 'interposer\\.o' defines it too, so the link may bind it there" \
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
    grep -Fq "this command names its output as '--output=joined.o'; name it as '-o <file>'" joined.err ||
        { cat joined.err >&2; fail "the joined output was refused, but not because of its spelling"; }

    # SPEC: BIND-003 -- a record bound to another symbol than the one a call
    # from the consumer links to is not that function's, wherever it is used.
    reseal bounded.cppli elsewhere.cppli "s/^linkage $halve\$/linkage $bounded_sub/"
    if "$CPPL" "-std=$standard" -c client.cpp -o elsewhere.o --cppl-import-interface=elsewhere.cppli \
        --cppl-import-interface=relay.cppli 2> elsewhere.err; then
        fail "a record bound to another symbol was used"
    fi
    grep -Fq "'elsewhere.cppli' binds the contract of 'halve' to the symbol '$bounded_sub', and a call from this translation unit is linked to '$halve'" elsewhere.err ||
        { cat elsewhere.err >&2; fail "the record of another symbol was refused, but not because of its symbol"; }
}

cases_begin "$run/cases"
for standard in c++17 c++20 c++23 c++26; do
    case_run in_standard "$standard"
done
cases_end
echo "no link relies on a record it does not link the implementation of"
