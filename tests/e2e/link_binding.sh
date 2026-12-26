#!/usr/bin/env bash
# SPEC: BIND-001, BIND-003, BIND-004, BIND-005, BIND-006, BIND-007
# TRUST.md TCB-BIND-001, TCB-BIND-002, TCB-BIND-003, TCB-BIND-004
#
# Contract evidence bound to the implementation it describes (RFC 0032
# CLI-030), on objects. `fixtures/link_binding/bounded.cpp` proves two
# contracts, `relay.cpp` proves one through bounded's, and `client.cpp` proves
# one through both units'. In c++17, c++20, c++23 and c++26:
#
#   - each interface names, by SHA-256, the object its compile wrote, and binds
#     every record to that object and to the native symbol defining the
#     function there; an inline function, which the object defines weakly, as
#     every unit using it does, has no record; writing the interface changes no
#     byte of the object;
#   - each interface names the records its unit's claims rest on, and only
#     those: an imported contract no claim was proven through is not among
#     them;
#   - a compile that relies on imported contracts reports that reliance as
#     conditional, pending a link that checks it, in text and in JSON, and a
#     compile that relies on none says so;
#   - a link cppl drives, importing the three interfaces, checks every record
#     against what it links, in any order of its inputs, links, and runs; its
#     report names each record, the input it is bound to by digest, and the
#     symbol that input defines, and states what it assumes;
#   - a link that imports no interface is the native link, unchanged.
#
# Every refusal is in tests/negative/link_binding.sh.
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
run=$(mktemp -d "$WORK/link-binding.XXXXXX")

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

in_standard() {
    local standard="$1" spelled bounded_add halve capped_sum
    # The standard as a pattern matches its own name.
    spelled=${standard//+/\\+}
    bounded_add=$(native_symbol bounded_add)
    halve=$(native_symbol halve)
    capped_sum=$(native_symbol capped_sum)
    mkdir "$run/$standard"
    cp "$FIXTURES"/link_binding/* "$run/$standard/"
    cd "$run/$standard"

    # SPEC: BIND-001 -- the interface names the object its compile wrote, by
    # digest, and binds every record to it and to the symbol defining it.
    "$CPPL" "-std=$standard" -c bounded.cpp -o bounded.o --cppl-emit-interface=bounded.cppli \
        --cppl-trust-report > bounded.report
    local object
    object=$(sha256 bounded.o)
    [ "$(grep -c '^object [0-9a-f]* /' bounded.cppli)" = 1 ] || fail "bounded's interface names other than one object"
    grep -Eq "^object $object /.*/$spelled/bounded\\.o$" bounded.cppli ||
        fail "bounded's interface does not name the object its compile wrote ($standard)"
    [ "$(grep -c '^entry ' bounded.cppli)" = 3 ] || fail "bounded recorded other than three contracts"
    [ "$(grep -c "^object $object\$" bounded.cppli)" = 3 ] ||
        fail "a record of bounded is not bound to the object its compile wrote ($standard)"
    grep -Fqx "linkage $bounded_add" bounded.cppli || fail "bounded_add is not bound to its symbol ($standard)"
    grep -Fqx "linkage $halve" bounded.cppli || fail "halve is not bound to its symbol ($standard)"
    grep -Fqx "linkage $capped_sum" bounded.cppli || fail "capped_sum is not bound to its symbol ($standard)"
    # SPEC: BIND-001 -- capped is inline: bounded.o defines it as every unit
    # using it does, weakly or in a COMDAT section, and no record of it is
    # written.
    grep -Eq '^Function contracts proven: +4$' bounded.report || fail "bounded did not prove capped ($standard)"
    ! grep -q '^entry c:@F@capped#i#$' bounded.cppli || fail "a record of the inline capped was written ($standard)"
    # A unit that imports nothing relies on nothing.
    ! grep -q '^relies ' bounded.cppli || fail "bounded's interface names a record it does not rest on"
    states '^Implementation binding: +no imported contract is relied on$' bounded.report

    # Writing the interface changes no byte of the object it binds.
    "$CPPL" "-std=$standard" -c bounded.cpp -o bounded-unbound.o
    cmp -s bounded.o bounded-unbound.o || fail "writing an interface changed the object ($standard)"

    # SPEC: BIND-004 -- relay's interface names the record its claim rests on,
    # and not the contract of halve, which it imports and does not use.
    "$CPPL" "-std=$standard" -c relay.cpp -o relay.o --cppl-import-interface=bounded.cppli \
        --cppl-emit-interface=relay.cppli
    [ "$(grep -c '^relies ' relay.cppli)" = 1 ] || fail "relay's interface names other than the one record it rests on"
    grep -Eq '^relies [0-9a-f]{64} c:@F@bounded_add#i#i#$' relay.cppli || fail "relay does not name bounded_add"

    # SPEC: BIND-005 -- a compile cannot see what is linked, so what it relies
    # on is conditional, in the text report and in JSON.
    "$CPPL" "-std=$standard" -c client.cpp -o client.o --cppl-import-interface=bounded.cppli \
        --cppl-import-interface=relay.cppli --cppl-emit-interface=client.cppli --cppl-trust-report \
        --cppl-emit-trust-report=client.json > client.report
    states '^Implementation binding: +conditional; 4 imported contracts are relied on pending link validation' \
        client.report
    states '"implementation_binding": "conditional"' client.json
    [ "$(grep -c '^relies ' client.cppli)" = 3 ] || fail "client's interface names other than the three records it rests on"

    # SPEC: BIND-004, BIND-005, BIND-006, BIND-007 -- the link checks every
    # record against what it links, links, and the program runs.
    "$CPPL" client.o relay.o bounded.o -o program.bin --cppl-import-interface=bounded.cppli \
        --cppl-import-interface=relay.cppli --cppl-import-interface=client.cppli --cppl-trust-report > link.report
    ./program.bin || fail "the linked program did not run ($standard)"
    states '^C\+\+L link binding report$' link.report
    states '^Interfaces bound to inputs: +3$' link.report
    states '^Records bound: +5$' link.report
    states '^Records relied on: +3 ' link.report
    states "^  bound: +contract of bounded_add \\[c:@F@bounded_add#i#i#\\], entry [0-9a-f]{16}, to 'bounded\\.o' \\(${object:0:16}\\), which defines '$(native_pattern "$bounded_add")'$" link.report
    states "^  bound: +contract of halve \\[c:@F@halve#i#\\], entry [0-9a-f]{16}, to 'bounded\\.o' \\(${object:0:16}\\), which defines '$(native_pattern "$halve")'$" link.report
    states "^  bound: +contract of relay \\[c:@F@relay#i#\\], entry [0-9a-f]{16}, to 'relay\\.o'" link.report
    states "^  bound: +contract of relayed_half \\[c:@F@relayed_half#i#\\], entry [0-9a-f]{16}, to 'client\\.o'" link.report
    states '^Loaded implementation: +none relied on is loaded at run time' link.report
    states '^Unchecked link inputs: +assumed not to define a bound symbol: libraries found with -l' link.report
    states '^Runtime binding: +assumed that no loader or unchecked library redirects a bound call' link.report

    # The order of the inputs and interfaces is the link's own.
    "$CPPL" --cppl-import-interface=client.cppli bounded.o --cppl-import-interface=relay.cppli client.o relay.o \
        --cppl-import-interface=bounded.cppli -o reordered.bin
    ./reordered.bin || fail "the program linked in another order did not run ($standard)"
    # Without a trust report, a checked link prints nothing of its own.
    "$CPPL" client.o relay.o bounded.o -o quiet.bin --cppl-import-interface=bounded.cppli \
        --cppl-import-interface=relay.cppli --cppl-import-interface=client.cppli > quiet.out
    [ ! -s quiet.out ] || fail "a link without a trust report printed: $(cat quiet.out)"
    # `-v` has Clang print the command that links beside the check.
    "$CPPL" -v client.o relay.o bounded.o -o verbose.bin --cppl-import-interface=bounded.cppli \
        --cppl-import-interface=relay.cppli --cppl-import-interface=client.cppli --cppl-trust-report \
        > verbose.report 2> verbose.err
    ./verbose.bin || fail "the program linked with '-v' did not run ($standard)"
    states '^Interfaces bound to inputs: +3$' verbose.report
    states '^ "[^"]*" .*verbose\.bin' verbose.err

    # A link that imports no interface is the native link: nothing is checked
    # and nothing is relied on. A linker may write the name of the program into
    # it, so both have the same.
    mkdir -p by-cppl by-clang
    "$CPPL" client.o relay.o bounded.o -o by-cppl/program > native.out
    [ ! -s native.out ] || fail "a link importing nothing printed: $(cat native.out)"
    ./by-cppl/program || fail "the natively linked program did not run ($standard)"
    "$CLANG" client.o relay.o bounded.o -o by-clang/program
    cmp -s by-cppl/program by-clang/program || fail "a link importing nothing is not the native link ($standard)"
}

cases_begin "$run/cases"
for standard in c++17 c++20 c++23 c++26; do
    case_run in_standard "$standard"
done
cases_end
echo "each record is bound to the object that defines it, and a cppl link relies on it only there"
