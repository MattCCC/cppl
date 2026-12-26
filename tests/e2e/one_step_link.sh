#!/usr/bin/env bash
# SPEC: BIND-004, BIND-005, BIND-006, BIND-008
# TRUST.md TCB-BIND-001, TCB-BIND-003, TCB-BIND-004
#
# A command that compiles and links in one step, relying on the interfaces it
# imports (RFC 0032 CLI-030), on the units of `fixtures/link_binding/`.
# `client.cpp` is compiled and linked by one command with the objects bounded's
# and relay's interfaces are bound to. In c++17, c++20, c++23 and c++26:
#
#   - the command checks every record it relies on against what it links, as a
#     link of objects does, links, and the program runs;
#   - its trust report, in text and in JSON, says that what it relies on was
#     validated, and what the link assumes;
#   - the inputs stand in any order, and beside an ordinary C++ source the same
#     command compiles;
#   - it leaves no object behind, and without a trust report prints nothing;
#   - coverage notes, split debug information, a time trace, stack usage, an
#     optimization record and saved temporaries stand where Clang puts them;
#   - a compile of the same unit alone still reports its reliance as
#     conditional.
#
# Every refusal is in tests/negative/one_step_link.sh.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/one-step-link.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

states() {
    grep -Eq -- "$1" "$2" || { cat "$2" >&2; fail "$2 does not state: $1"; }
}

in_standard() {
    local standard="$1"
    mkdir "$run/$standard"
    cp "$FIXTURES"/link_binding/* "$run/$standard/"
    cd "$run/$standard"
    "$CPPL" "-std=$standard" -c bounded.cpp -o bounded.o --cppl-emit-interface=bounded.cppli
    "$CPPL" "-std=$standard" -c relay.cpp -o relay.o --cppl-import-interface=bounded.cppli \
        --cppl-emit-interface=relay.cppli
    local imports=(--cppl-import-interface=bounded.cppli --cppl-import-interface=relay.cppli)

    # SPEC: BIND-004, BIND-005 -- the command sees what it links, and checks it.
    "$CPPL" "-std=$standard" client.cpp relay.o bounded.o -o program.bin "${imports[@]}" --cppl-trust-report \
        --cppl-emit-trust-report=program.json > program.report
    ./program.bin || fail "the program linked in one step did not run ($standard)"
    states '^Implementation binding: +validated; 4 imported contracts are relied on, each bound to an input this command links' \
        program.report
    ! grep -q 'pending link validation' program.report || fail "a validated link reported its reliance as conditional"
    states '^C\+\+L link binding report$' program.report
    states '^Interfaces bound to inputs: +2$' program.report
    states '^Records bound: +4$' program.report
    states "^  bound: +contract of relay \\[c:@F@relay#i#\\], entry [0-9a-f]{16}, to 'relay\\.o'" program.report
    states '^Records relied on: +3 that the claims of the units compiled here or with interfaces here rest on' \
        program.report
    states '^Loaded implementation: +none relied on is loaded at run time' program.report
    states '^Unchecked link inputs: +assumed not to define a bound symbol: libraries found with -l' program.report
    states '"implementation_binding": "validated"' program.json
    states '"records_bound": 4' program.json
    states '"records_relied_on": 3' program.json
    states '"records_assumed_of_loaded_libraries": 0' program.json
    states '"unchecked_link_inputs": "assumed_not_to_define_a_bound_symbol"' program.json
    # An interface's origin is no more authenticated for its link being checked.
    states '"interface_provenance": "unauthenticated"' program.json

    # The order is the command's own, and an ordinary C++ source is compiled
    # beside the unit, whose language is selected for it alone.
    printf 'unsigned twice(unsigned x) {\n    return 2u * x;\n}\n' > twice.cpp
    "$CPPL" "-std=$standard" -I . bounded.o twice.cpp -x c++ client.cpp -x none relay.o -L . -o ordered.bin \
        "${imports[@]}" > ordered.out 2> ordered.err || {
        cat ordered.err >&2
        fail "refused in another order ($standard)"
    }
    ./ordered.bin || fail "the program linked in another order did not run ($standard)"
    [ ! -s ordered.out ] || fail "a command without a trust report printed: $(cat ordered.out)"
    # An assembler input also writes an object, but has no C++ source
    # snapshot. It must not shift the comparison to the wrong unit.
    printf '.text\n' > empty.s
    "$CPPL" "-std=$standard" empty.s client.cpp relay.o bounded.o "${imports[@]}" -o assembly.bin
    ./assembly.bin || fail "assembly before the client changed the program ($standard)"
    for object in client.o twice.o; do
        [ ! -e "$object" ] || fail "a command that links left $object behind"
    done

    # Side files stand where Clang puts those of a command that links what it
    # compiles: after the output, or beside it, or after the source in the
    # current directory. The link is validated as any is, and the program runs.
    mkdir -p built
    local side=("-std=$standard" client.cpp relay.o bounded.o "${imports[@]}" -o)
    "$CPPL" --coverage "${side[@]}" built/covered.bin
    [ -s built/covered.bin-client.gcno ] || fail "no coverage notes stand after the output ($standard)"
    ./built/covered.bin || fail "the covered program did not run ($standard)"
    [ -s built/covered.bin-client.gcda ] || fail "the program wrote no coverage data after its name ($standard)"
    "$CPPL" -ftime-trace "${side[@]}" built/traced.bin
    [ -s built/traced.bin-client.json ] || fail "no time trace stands after the output ($standard)"
    "$CPPL" -fstack-usage "${side[@]}" built/stack.bin
    [ -e built/stack.su ] || fail "no stack usage stands after the output ($standard)"
    "$CPPL" -O1 -fsave-optimization-record "${side[@]}" built/recorded.bin
    [ -e client.opt.yaml ] || fail "no optimization record stands after the source ($standard)"
    if [ "$(uname -s)" = Linux ]; then
        "$CPPL" -g -gsplit-dwarf "${side[@]}" built/split.bin
        [ -s built/split.bin-client.dwo ] || fail "no split debug information stands after the output ($standard)"
    fi
    [ ! -e client.o ] || fail "a command that links left client.o behind"
    "$CPPL" -save-temps=obj "${side[@]}" built/saved.bin
    { [ -s built/client.o ] && [ -s built/client.s ]; } || fail "the temporaries are not beside the output ($standard)"
    ./built/saved.bin || fail "the program linked from a saved object did not run ($standard)"
    "$CPPL" -save-temps "${side[@]}" built/kept.bin
    { [ -s client.o ] && [ -s client.s ]; } || fail "the temporaries are not in the current directory ($standard)"

    # SPEC: BIND-005 -- a compile that links nothing cannot see what will be.
    "$CPPL" "-std=$standard" -c client.cpp -o client.o "${imports[@]}" --cppl-emit-trust-report=client.json
    states '"implementation_binding": "conditional"' client.json
    ! grep -q '"link_binding"' client.json || fail "a compile that links nothing reported a link"
}

cases_begin "$run/cases"
for standard in c++17 c++20 c++23 c++26; do
    case_run in_standard "$standard"
done
cases_end
echo "a command that compiles and links relies on a record only where it links what the record is bound to"
