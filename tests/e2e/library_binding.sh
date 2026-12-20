#!/usr/bin/env bash
# SPEC: BIND-002, BIND-004, BIND-005, BIND-006, BIND-007
# TRUST.md TCB-BIND-002, TCB-BIND-004
#
# Contract evidence bound to the libraries the native toolchain builds (RFC
# 0032 CLI-030), on an ELF host. cppl builds a static library and shared ones
# from the units of fixtures/link_binding/, each with its interface, and links
# a program against each. In c++17, c++20, c++23 and c++26:
#
#   - a library's interface names the library by SHA-256, and every object it
#     was built from; each record keeps the object that defines it; and what a
#     unit of the library rests on that another unit of it records is bound by
#     the library's own link, and is not relied on outside it;
#   - binding changes no byte of the library;
#   - a unit compiles against a library's interface as against its units';
#   - a program links against the archive, checked member by member, and runs,
#     its records bound to the archive by digest;
#   - a program links against the shared library, checked, and runs; its
#     report states that the library loaded at run time is assumed to be the
#     one bound;
#   - a shared library's records of functions it does not export are kept,
#     marked so, and a program relies on them through the records of the
#     library resting on them.
#
# Every refusal is in tests/negative/library_binding.sh. On a host whose
# toolchain builds no ELF libraries this is skipped, never passed: it exits
# 77, which CTest reports as skipped (tests/CMakeLists.txt).
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"
# shellcheck source=../support/native_symbols.sh
source "$(dirname "$0")/../support/native_symbols.sh"

if [ "$native_host" != elf ]; then
    echo "skipped: this host's toolchain builds no ELF libraries"
    exit 77
fi

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/library-binding.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

sha256() {
    if command -v sha256sum > /dev/null 2>&1; then
        sha256sum < "$1" | cut -d' ' -f1
    else
        shasum -a 256 < "$1" | cut -d' ' -f1
    fi
}

states() {
    grep -Eq -- "$1" "$2" || { cat "$2" >&2; fail "$2 does not state: $1"; }
}

units=(--cppl-import-interface=bounded.cppli --cppl-import-interface=relay.cppli)

in_standard() {
    local standard="$1" spelled bounded relay archive shared hidden
    # The standard as a pattern matches its own name.
    spelled=${standard//+/\\+}
    mkdir "$run/$standard"
    cp "$FIXTURES"/link_binding/* "$run/$standard/"
    cd "$run/$standard"
    "$CPPL" "-std=$standard" -fPIC -c bounded.cpp -o bounded.o --cppl-emit-interface=bounded.cppli
    "$CPPL" "-std=$standard" -fPIC -c relay.cpp -o relay.o "${units[0]}" --cppl-emit-interface=relay.cppli
    "$CPPL" "-std=$standard" -fPIC -c client.cpp -o client.o "${units[@]}" --cppl-emit-interface=client.cppli
    bounded=$(sha256 bounded.o)
    relay=$(sha256 relay.o)

    # SPEC: BIND-002 -- the archive's interface names it, and both objects it
    # was built from, and binds each record to the one defining it.
    "$CPPL" --emit-static-lib bounded.o relay.o -o libbounded.a "${units[@]}" \
        --cppl-emit-interface=libbounded.cppli --cppl-trust-report > archive.report
    archive=$(sha256 libbounded.a)
    grep -Eq "^library $archive /.*/$spelled/libbounded\\.a$" libbounded.cppli ||
        fail "the archive's interface does not name the archive ($standard)"
    [ "$(grep -c '^object [0-9a-f]* /' libbounded.cppli)" = 2 ] || fail "the archive's interface names other than two objects"
    grep -Eq "^object $bounded /.*/$spelled/bounded\\.o$" libbounded.cppli || fail "bounded.o is not named ($standard)"
    grep -Eq "^object $relay /.*/$spelled/relay\\.o$" libbounded.cppli || fail "relay.o is not named ($standard)"
    [ "$(grep -c '^entry ' libbounded.cppli)" = 4 ] || fail "the archive's interface holds other than four records"
    [ "$(grep -c "^object $bounded\$" libbounded.cppli)" = 3 ] || fail "bounded's records are not bound to bounded.o"
    [ "$(grep -c "^object $relay\$" libbounded.cppli)" = 1 ] || fail "relay's record is not bound to relay.o"
    # relay rests on bounded_add, which the archive's own link bound.
    ! grep -q '^relies ' libbounded.cppli || fail "the archive relies outside on a record it holds ($standard)"
    ! grep -q '^unexported$' libbounded.cppli || fail "an archive's record is marked unexported"
    states '^C\+\+L library binding report$' archive.report
    states "^Library: +'.*/libbounded\\.a' \\(${archive:0:16}\\)$" archive.report
    states '^Built from: +2 inputs, 2 of them objects of units whose interfaces this command imports$' archive.report
    states '^Records bound: +4, ' archive.report
    states '^Records relied on outside: +0, ' archive.report
    # Binding changes no byte of the library the native toolchain builds.
    "$CPPL" --emit-static-lib bounded.o relay.o -o libplain.a
    cmp -s libbounded.a libplain.a || fail "binding changed the archive ($standard)"

    # A unit compiles against the archive's interface as against its units'.
    "$CPPL" "-std=$standard" -fPIC -c client.cpp -o client-of-library.o --cppl-import-interface=libbounded.cppli \
        --cppl-trust-report > client-of-library.report
    states '^Implementation binding: +conditional; 4 imported contracts are relied on pending link validation' \
        client-of-library.report
    cmp -s client.o client-of-library.o || fail "the unit compiled against the library is another object ($standard)"

    # SPEC: BIND-004, BIND-005, BIND-006 -- a program linked against the
    # archive, checked member by member, runs.
    "$CPPL" client.o libbounded.a -o archive-program.bin --cppl-import-interface=client.cppli \
        --cppl-import-interface=libbounded.cppli --cppl-trust-report > archive-link.report
    ./archive-program.bin || fail "the program linked against the archive did not run ($standard)"
    states '^Interfaces bound to inputs: +2$' archive-link.report
    states '^Records bound: +5$' archive-link.report
    states '^Records relied on: +3 ' archive-link.report
    states "^  bound: +contract of bounded_add \\[c:@F@bounded_add#i#i#\\], entry [0-9a-f]{16}, to 'libbounded\\.a' \\(${archive:0:16}\\), which defines '$(native_pattern "$(native_symbol bounded_add)")'$" archive-link.report
    states "^  bound: +contract of relay \\[c:@F@relay#i#\\], entry [0-9a-f]{16}, to 'libbounded\\.a' \\(${archive:0:16}\\)" archive-link.report
    states '^Loaded implementation: +none relied on is loaded at run time' archive-link.report

    # SPEC: BIND-002 -- the shared library's interface: its records, each
    # exported, and nothing relied on outside it.
    "$CPPL" -shared bounded.o relay.o -o libbounded.so "${units[@]}" --cppl-emit-interface=libshared.cppli \
        --cppl-trust-report > shared.report
    shared=$(sha256 libbounded.so)
    grep -Eq "^library $shared /.*/$spelled/libbounded\\.so$" libshared.cppli ||
        fail "the shared library's interface does not name it ($standard)"
    [ "$(grep -c '^entry ' libshared.cppli)" = 4 ] || fail "the shared library's interface holds other than four records"
    ! grep -q '^unexported$' libshared.cppli || fail "a record of an exported function is marked unexported"
    ! grep -q '^relies ' libshared.cppli || fail "the shared library relies outside on a record it holds"
    states '^Records not exported: +0, ' shared.report
    "$CPPL" -shared bounded.o relay.o -o libplain.so
    cmp -s libbounded.so libplain.so || fail "binding changed the shared library ($standard)"

    # SPEC: BIND-007 -- a program linked against it runs, and the library it
    # loads is assumed to be the one bound.
    "$CPPL" client.o libbounded.so -o shared-program.bin "-Wl,-rpath,$PWD" --cppl-import-interface=client.cppli \
        --cppl-import-interface=libshared.cppli --cppl-trust-report > shared-link.report
    ./shared-program.bin || fail "the program linked against the shared library did not run ($standard)"
    states '^Records bound: +5$' shared-link.report
    states "^  bound: +contract of halve \\[c:@F@halve#i#\\], entry [0-9a-f]{16}, to 'libbounded\\.so' \\(${shared:0:16}\\), which defines '$(native_pattern "$(native_symbol halve)")'$" shared-link.report
    states '^Loaded implementation: +assumed; 4 records are bound to shared libraries, and the library loaded at run time is assumed to be the one bound here \(SPEC\.md Annex L\.5\)$' shared-link.report

    # SPEC: BIND-002 -- a shared library exporting only relay and halve keeps
    # the records of bounded_add and capped_sum, marked unexported; relay's
    # claim rests on bounded_add, bound by the library's own link.
    printf '{ global: %s; %s; local: *; };\n' "$(native_symbol relay)" "$(native_symbol halve)" > exports.map
    "$CPPL" -shared bounded.o relay.o -o libhidden.so -Wl,--version-script=exports.map "${units[@]}" \
        --cppl-emit-interface=libhidden.cppli --cppl-trust-report > hidden.report
    hidden=$(sha256 libhidden.so)
    [ "$(grep -c '^entry ' libhidden.cppli)" = 4 ] || fail "the hidden library's interface holds other than four records"
    [ "$(grep -c '^unexported$' libhidden.cppli)" = 2 ] || fail "other than two records are marked unexported ($standard)"
    states '^Records not exported: +2, ' hidden.report
    "$CPPL" client.o libhidden.so -o hidden-program.bin "-Wl,-rpath,$PWD" --cppl-import-interface=client.cppli \
        --cppl-import-interface=libhidden.cppli --cppl-trust-report > hidden-link.report
    ./hidden-program.bin || fail "the program linked against the hidden library did not run ($standard)"
    states '^Records relied on: +3 ' hidden-link.report
    states "^  bound: +contract of bounded_add \\[c:@F@bounded_add#i#i#\\], entry [0-9a-f]{16}, to 'libhidden\\.so' \\(${hidden:0:16}\\), which keeps to itself '$(native_pattern "$(native_symbol bounded_add)")'$" hidden-link.report
}

cases_begin "$run/cases"
for standard in c++17 c++20 c++23 c++26; do
    case_run in_standard "$standard"
done
cases_end
echo "each library's interface binds its records to the library and the objects it was built from"
