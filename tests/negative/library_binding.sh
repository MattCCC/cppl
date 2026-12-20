#!/usr/bin/env bash
# SPEC: BIND-002, BIND-004, BIND-005, BIND-006
# TRUST.md TCB-BIND-002, TCB-BIND-003
#
# Every way a link must not rely on the records of a library (RFC 0032
# CLI-030), on an ELF host, and every library a link must not bind. The
# libraries are built from fixtures/link_binding/, as
# tests/e2e/library_binding.sh shows them building and linking. Each refusal
# below is paired with the intact build or link it differs from in one thing,
# accepted, and each refused command writes nothing. In c++17, c++20 and
# c++23:
#
#   - another library in the place of the one bound, and the library rebuilt
#     after it was bound, as an archive and as a shared library;
#   - a missing binding, a symbol the bound library does not define, another
#     input defining a bound symbol, and a tampered interface;
#   - an archive holding a member that is none of the objects its interface
#     names, one holding none that is the object a record is bound to, a
#     record bound to a member that does not define its symbol, and an archive
#     holding two members defining a bound symbol;
#   - a record marked unexported bound to an archive, and a unit calling a
#     function its library does not export;
#   - a library build that cannot be bound: one that builds no library, that
#     imports no interface, that asks for two kinds of library, that names its
#     library in another spelling, whose units' objects are not the ones
#     bound, that were verified under different configurations or from
#     different content of one source, or that imports no unit's interface;
#     an interface an earlier build left is withdrawn.
#
# On a host whose toolchain builds no ELF libraries this is skipped, never
# passed: it exits 77, which CTest reports as skipped (tests/CMakeLists.txt).
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"
# shellcheck source=../support/native_symbols.sh
source "$(dirname "$0")/../support/native_symbols.sh"

if [ "$native_host" != elf ]; then
    echo "skipped: this host's toolchain builds no ELF libraries"
    exit 77
fi

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/library-binding-refused.XXXXXX")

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

units=(--cppl-import-interface=bounded.cppli --cppl-import-interface=relay.cppli)

in_standard() {
    local standard="$1" spelled bounded_add bounded_sub
    # The standard as a pattern matches its own name.
    spelled=${standard//+/\\+}
    bounded_add=$(native_symbol bounded_add)
    bounded_sub=$(native_symbol bounded_sub)
    mkdir "$run/$standard"
    cp "$FIXTURES"/link_binding/* "$run/$standard/"
    cd "$run/$standard"
    "$CPPL" "-std=$standard" -fPIC -c bounded.cpp -o bounded.o --cppl-emit-interface=bounded.cppli
    "$CPPL" "-std=$standard" -fPIC -c relay.cpp -o relay.o "${units[0]}" --cppl-emit-interface=relay.cppli
    "$CPPL" "-std=$standard" -fPIC -c client.cpp -o client.o "${units[@]}" --cppl-emit-interface=client.cppli
    "$CLANG" "-std=$standard" -fPIC -c impostor.cpp -o impostor.o
    "$CLANG" "-std=$standard" -fPIC -c interposer.cpp -o interposer.o
    "$CPPL" --emit-static-lib bounded.o relay.o -o libbounded.a "${units[@]}" --cppl-emit-interface=libbounded.cppli
    "$CPPL" -shared bounded.o relay.o -o libbounded.so "${units[@]}" --cppl-emit-interface=libshared.cppli
    "$CPPL" --emit-static-lib impostor.o relay.o -o libother.a
    "$CPPL" -shared impostor.o relay.o -o libother.so

    # The intact links, accepted.
    local archive=(--cppl-import-interface=client.cppli --cppl-import-interface=libbounded.cppli)
    local shared=(--cppl-import-interface=client.cppli --cppl-import-interface=libshared.cppli)
    "$CPPL" client.o libbounded.a -o intact-archive.bin "${archive[@]}"
    ./intact-archive.bin || fail "the intact program of the archive did not run ($standard)"
    "$CPPL" client.o libbounded.so -o intact-shared.bin "-Wl,-rpath,$PWD" "${shared[@]}"
    ./intact-shared.bin || fail "the intact program of the shared library did not run ($standard)"

    # SPEC: BIND-004 -- another library in the place of the one bound, and the
    # library rebuilt at its path after it was bound.
    local unbound_archive="is bound to the library '[^']*/$spelled/libbounded\\.a' \\([0-9a-f]{16}\\), and no input of this link is that library: it was rebuilt, replaced or not linked"
    local unbound_shared="is bound to the library '[^']*/$spelled/libbounded\\.so' \\([0-9a-f]{16}\\), and no input of this link is that library: it was rebuilt, replaced or not linked"
    refused other_archive "$unbound_archive" client.o libother.a "${archive[@]}"
    refused other_shared "$unbound_shared" client.o libother.so "-Wl,-rpath,$PWD" "${shared[@]}"
    refused archive_unlinked "$unbound_archive" client.o relay.o bounded.o "${archive[@]}"
    mkdir swapped
    cp client.o client.cppli libbounded.cppli libshared.cppli swapped/
    (
        cd swapped
        "$CPPL" --emit-static-lib ../impostor.o ../relay.o -o libbounded.a
        "$CPPL" -shared ../impostor.o ../relay.o -o libbounded.so
        refused swapped_archive "$unbound_archive" client.o libbounded.a "${archive[@]}"
        refused swapped_shared "$unbound_shared" client.o libbounded.so "${shared[@]}"
    )
    # The native linker takes each of them; only the binding refuses.
    "$CLANG" client.o libother.a -o other-native.bin

    # SPEC: BIND-004 -- client's claims rest on records no imported interface
    # binds.
    refused missing_library "the claims of 'client\\.cppli' rest on the record of 'c:@F@relay#i#'" \
        client.o libbounded.so "-Wl,-rpath,$PWD" --cppl-import-interface=client.cppli

    # SPEC: BIND-005 -- a record bound to a symbol the library does not
    # define.
    reseal libshared.cppli undefined.cppli "s/^linkage $bounded_add\$/linkage $bounded_sub/"
    refused undefined_symbol "the record of 'bounded_add' in 'undefined\\.cppli' is bound to the symbol '$(native_pattern "$bounded_sub")', which 'libbounded\\.so' does not define" \
        client.o libbounded.so --cppl-import-interface=client.cppli --cppl-import-interface=undefined.cppli

    # SPEC: BIND-006 -- another input defines bounded_add, which the native
    # linker accepts.
    "$CLANG" client.o interposer.o libbounded.so "-Wl,-rpath,$PWD" -o interposed-native.bin
    refused interposed "the record of 'bounded_add' in 'libshared\\.cppli' is bound to the symbol '$(native_pattern "$bounded_add")' of 'libbounded\\.so', and 'interposer\\.o' defines it too, so the link may bind it there" \
        client.o interposer.o libbounded.so "${shared[@]}"

    # SPEC: BIND-002 -- a library's interface edited without its checksum.
    sed "s/^linkage $bounded_add\$/linkage $bounded_sub/" libbounded.cppli > tampered.cppli
    cmp -s libbounded.cppli tampered.cppli && fail "the tampering changed nothing"
    refused tampered "cannot use verification interface 'tampered\\.cppli': it is corrupt: its checksum does not match its content" \
        client.o libbounded.a --cppl-import-interface=client.cppli --cppl-import-interface=tampered.cppli

    # SPEC: BIND-002 -- the archive is checked member by member: an interface
    # naming libother.a as the library holds no impostor.o among its objects,
    # and an archive holding bounded.o twice defines bounded_add twice.
    local archive_digest
    archive_digest=$(sha256 < libbounded.a)
    reseal libbounded.cppli forged.cppli "s/^library $archive_digest /library $(sha256 < libother.a) /"
    refused foreign_member "the archive 'libother\\.a' holds the member 'impostor\\.o' \\([0-9a-f]{16}\\), which is none of the objects verification interface 'forged\\.cppli' names it was built from" \
        client.o libother.a --cppl-import-interface=client.cppli --cppl-import-interface=forged.cppli
    cp bounded.o again.o
    "$CPPL" --emit-static-lib bounded.o relay.o again.o -o libtwice.a
    reseal libbounded.cppli twice.cppli "s/^library $archive_digest /library $(sha256 < libtwice.a) /"
    refused member_twice "the record of 'bounded_add' in 'twice\\.cppli' is bound to the symbol '$(native_pattern "$bounded_add")' of the member 'bounded\\.o' of 'libtwice\\.a', and its member 'again\\.o' defines it too, so the link may take that one" \
        client.o libtwice.a --cppl-import-interface=client.cppli --cppl-import-interface=twice.cppli

    # SPEC: BIND-002 -- an interface naming impostor.o among its objects, and
    # libother.a as its library: each member of the archive is one of its
    # objects, and none is the bounded.o the record of bounded_add is bound
    # to, though impostor.o defines its symbol.
    sed '$d' libbounded.cppli | sed "s/^library $archive_digest /library $(sha256 < libother.a) /" > absent.unsorted
    {
        sed -n -E '1,/^object [0-9a-f]{64} /{/^object [0-9a-f]{64} /!p;}' absent.unsorted
        {
            grep -E '^object [0-9a-f]{64} ' absent.unsorted
            printf 'object %s %s\n' "$(sha256 < impostor.o)" "$PWD/impostor.o"
        } | LC_ALL=C sort
        sed -n -E '/^object [0-9a-f]{64} /,$p' absent.unsorted | grep -v -E '^object [0-9a-f]{64} '
    } > absent.cppli.body
    { cat absent.cppli.body; printf 'checksum %s\n' "$(sha256 < absent.cppli.body)"; } > absent.cppli
    refused absent_member "the record of 'bounded_add' in 'absent\\.cppli' is bound to the object [0-9a-f]{16}, which 'libother\\.a' holds no member of" \
        client.o libother.a --cppl-import-interface=client.cppli --cppl-import-interface=absent.cppli

    # SPEC: BIND-002 -- the record of bounded_add bound to the member relay.o,
    # which does not define it, while the member bounded.o does.
    reseal libbounded.cppli wrong-member.cppli "/^linkage $bounded_add\$/{n;s/^object .*/object $(sha256 < relay.o)/;}"
    refused wrong_member "the record of 'bounded_add' in 'wrong-member\\.cppli' is bound to the symbol '$(native_pattern "$bounded_add")' of the member 'relay\\.o' of 'libbounded\\.a', which does not define it as code" \
        client.o libbounded.a --cppl-import-interface=client.cppli --cppl-import-interface=wrong-member.cppli

    # SPEC: BIND-002 -- only a shared library leaves a function unexported.
    reseal libbounded.cppli unexported.cppli "/^linkage $bounded_add\$/{n;s/\$/\\nunexported/;}"
    refused unexported_archive "the record of 'bounded_add' in 'unexported\\.cppli' is marked unexported, and 'libbounded\\.a' is not a shared library" \
        client.o libbounded.a --cppl-import-interface=client.cppli --cppl-import-interface=unexported.cppli

    # SPEC: BIND-002 -- a unit calling a function its library does not export
    # is not linked to the definition the record is bound to.
    printf '{ global: %s; %s; local: *; };\n' "$(native_symbol relay)" "$(native_symbol halve)" > exports.map
    "$CPPL" -shared bounded.o relay.o -o libhidden.so -Wl,--version-script=exports.map "${units[@]}" \
        --cppl-emit-interface=libhidden.cppli
    "$CPPL" "-std=$standard" -fPIC -c relay.cpp -o relay-of-library.o --cppl-import-interface=libshared.cppli
    if "$CPPL" "-std=$standard" -fPIC -c relay.cpp -o relay-hidden.o --cppl-import-interface=libhidden.cppli \
        2> relay-hidden.err; then
        fail "a unit used the record of a function its library does not export"
    fi
    grep -Fq "'libhidden.cppli' binds the contract of 'bounded_add' to the symbol '$bounded_add', which the library it describes does not export, so no call from this translation unit is linked to it" relay-hidden.err ||
        { cat relay-hidden.err >&2; fail "the unexported record was refused, but not because it is unexported"; }

    # SPEC: BIND-002 -- library builds that cannot be bound, each beside the
    # intact one: no interface is written, and one an earlier build left is
    # withdrawn.
    "$CPPL" -shared bounded.o relay.o -o libagain.so "${units[@]}" --cppl-emit-interface=stale.cppli
    [ -s stale.cppli ] || fail "the intact library build wrote no interface"
    local step="'--cppl-emit-interface' on a link records the interface of the library it builds from the interfaces it imports, and"
    refused no_library "$step this command builds no library" bounded.o relay.o client.o "${units[@]}" \
        --cppl-emit-interface=none.cppli
    refused no_import "$step this command imports none" -shared bounded.o relay.o --cppl-emit-interface=none.cppli
    refused two_kinds "$step this command asks for both a shared and a static library" -shared --emit-static-lib \
        bounded.o relay.o "${units[@]}" --cppl-emit-interface=none.cppli
    [ ! -e none.cppli ] || fail "an interface was written for a library build that cannot be bound"
    if "$CPPL" -shared bounded.o relay.o --output=libjoined.so "${units[@]}" --cppl-emit-interface=joined.cppli \
        2> joined.err; then
        fail "accepted a library named in a spelling the binding does not read"
    fi
    grep -Fq "this command names its output as '--output=libjoined.so'; name it as '-o <file>'" joined.err ||
        { cat joined.err >&2; fail "the joined output was refused, but not because of its spelling"; }
    mkdir rebuilt
    "$CPPL" "-std=$standard" -fPIC -O1 -c bounded.cpp -o rebuilt/bounded.o
    refused rebuilt_unit "verification interface 'bounded\\.cppli' is bound to the object '[^']*/$spelled/bounded\\.o' \\([0-9a-f]{16}\\), and no input of this link is that object" \
        -shared rebuilt/bounded.o relay.o "${units[@]}" --cppl-emit-interface=stale.cppli
    [ ! -e stale.cppli ] || fail "a failed library build left the interface of an earlier one"
    reseal relay.cppli relay-other.cppli 's/^language .*/language c++98/'
    refused configurations "verification interfaces 'bounded\\.cppli' and 'relay-other\\.cppli' were produced under different configurations, and a library's interface records one" \
        -shared bounded.o relay.o --cppl-import-interface=bounded.cppli --cppl-import-interface=relay-other.cppli \
        --cppl-emit-interface=configurations.cppli
    reseal relay.cppli relay-header.cppli "s|^source [0-9a-f]* \\(.*/bounded\\.hpp\\)\$|source $(printf '%064d' 0) \\1|"
    refused sources "verification interface 'relay-header\\.cppli' records other content for '[^']*/bounded\\.hpp' than another unit of the library was preprocessed from" \
        -shared bounded.o relay.o --cppl-import-interface=bounded.cppli --cppl-import-interface=relay-header.cppli \
        --cppl-emit-interface=sources.cppli
    refused no_unit "no interface this command imports is bound to an object the library is built from" \
        -shared client.o libbounded.so "-Wl,-rpath,$PWD" --cppl-import-interface=libshared.cppli \
        --cppl-emit-interface=no-unit.cppli
}

cases_begin "$run/cases"
for standard in c++17 c++20 c++23 c++26; do
    case_run in_standard "$standard"
done
cases_end
echo "no link relies on a record of a library it does not link, and no library is bound to what it was not built from"
