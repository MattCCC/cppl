#!/usr/bin/env bash
# SPEC: CORRECT-001, CORRECT-002, CORRECT-005, CORRECT-007
#
# A contract that a loop makes partial states what holds where the function
# returns, and the program cppl builds returns only where that loop ends
# (SPEC.md CORRECT-007).
#
# C++ lets an implementation assume that a loop without an observable effect
# ends ([intro.progress]). From -O1 on Clang does: it deletes such a loop, so
# the function returns where the loop does not end, and there its contract is
# false. cppl compiles a unit with such a function without that assumption. At
# -O2, in c++17, c++20, c++23 and c++26:
#
#   - each form of such a loop, on `fixtures/unending_loops/own.cpp`, returns
#     where the loop ends and runs on where it does not. The same text compiled
#     by Clang alone returns there, so these are loops that Clang does delete;
#   - the option that says so is the one difference to what Clang alone makes of
#     the erased text, and a unit whose loops are all shown to end, or stand in
#     an unsafe block (`ending.cpp`), has none;
#   - so for a unit named after `--`, for each unit of a command that names
#     several, for one that the same command links with what it relies on, and
#     where the loop stands in a function of a header, of another unit whose
#     interface is imported, or of a module.
#
# Every refusal is in tests/negative/unending_loops.sh.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/unending_loops"
WORK="$3"
CLANG="$4"
# shellcheck source=../support/equivalence.sh
source "$(dirname "$0")/../support/equivalence.sh"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/unending-loops.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

# own_directory <name>: the case works in a directory of its own, on copies.
own_directory() {
    mkdir "$run/$1"
    cp "$FIXTURES"/* "$run/$1/"
    cd "$run/$1"
}

# returns <expected> <program> <arguments...>: the program ends well and prints
# <expected>.
returns() {
    local expected="$1" printed
    shift
    printed=$("$@") || fail "'$*' failed, or did not return where its loop ends"
    [ "$printed" = "$expected" ] || fail "'$*' printed '$printed', not '$expected'"
}

# runs_on <program> <arguments...>: the program says nothing and is still
# running after a second of processor time, for which it is stopped.
runs_on() {
    local printed status=0
    printed=$(ulimit -S -c 0 -t 1 && exec "$@") || status=$?
    [ "$status" -gt 128 ] && [ "$(kill -l "$status")" = XCPU ] ||
        fail "'$*' ended with status $status where its loop does not end, and printed '$printed'"
    [ -z "$printed" ] || fail "'$*' printed '$printed' before its loop, which does not end"
}

# What Clang generates before any of its passes has run says of each function
# and of each loop whether it may be taken to end.
generated=(-O2 -w -Xclang -disable-llvm-passes -S -emit-llvm)

# keeps_loops <name> <file.ll>: no loop of the unit may be taken to end.
keeps_loops() {
    grep -q '^define' "$2" || fail "$1 defines no function, so it shows nothing"
    if grep -q mustprogress "$2"; then
        fail "Clang may take the loops of $1 to end"
    fi
}

# ends_loops <name> <file.ll>: they may, as in what Clang compiles by itself.
ends_loops() {
    grep -q mustprogress "$2" || fail "$1 is compiled as if a loop of it might not end"
}

# units <standard>: the option, and nothing else.
units() {
    local standard="-std=$1"
    own_directory "$1"
    "$CPPL" "$standard" "${generated[@]}" own.cpp -o own.ll
    keeps_loops "own.cpp ($1)" own.ll
    "$CPPL" "$standard" "${generated[@]}" ending.cpp -o ending.ll
    ends_loops "ending.cpp ($1)" ending.ll

    assembly own.built "$CPPL" "$standard" -O2 -w own.cpp --cppl-emit-projection=own.ii
    assembly own.kept "$CLANG" "$standard" -O2 -w -fno-finite-loops own.ii
    same_code "own.cpp and its erased text under -fno-finite-loops ($1)" own.built own.kept
    assembly own.plain "$CLANG" "$standard" -O2 -w own.ii
    ! cmp -s own.built own.plain || fail "Clang alone keeps the loops of own.cpp ($1), so this test shows nothing"
    assembly ending.built "$CPPL" "$standard" -O2 -w ending.cpp --cppl-emit-projection=ending.ii
    assembly ending.plain "$CLANG" "$standard" -O2 -w ending.ii
    same_code "ending.cpp and its erased text ($1)" ending.built ending.plain
}

# programs: what the programs then do.
programs() {
    own_directory programs
    "$CPPL" -std=c++20 -O2 -w own.cpp -o own --cppl-emit-projection=own.ii
    "$CLANG" -std=c++20 -O2 -w own.ii -o plain
    "$CPPL" -std=c++20 -O2 -w ending.cpp -o ending
    returns '' ./ending
}

# form <name>: one form of a loop, on an even number and on an odd one.
form() {
    cd "$run/programs"
    returns "$1 returned 1 for 4" ./own "$1" 4
    runs_on ./own "$1" 3
    returns "$1 returned 1 for 3" ./plain "$1" 3
}

# commands: whatever else the command says.
commands() {
    own_directory commands
    # The unit is the last argument, and what stands after `--` is no option.
    "$CPPL" -std=c++20 "${generated[@]}" -o ended.ll -- own.cpp
    keeps_loops 'a unit named after --' ended.ll
    # Two units have one list of options between them, in either order.
    "$CPPL" -std=c++20 "${generated[@]}" own.cpp ending.cpp
    keeps_loops 'the first of two units' own.ll
    mkdir reversed
    (cd reversed && "$CPPL" -std=c++20 "${generated[@]}" ../ending.cpp ../own.cpp)
    keeps_loops 'the second of two units' reversed/own.ll
    # The user may say the same, and may take back that loops end.
    "$CPPL" -std=c++20 "${generated[@]}" -fno-finite-loops own.cpp -o said.ll
    keeps_loops 'own.cpp under -fno-finite-loops' said.ll
    "$CPPL" -std=c++20 "${generated[@]}" -ffinite-loops -fno-finite-loops own.cpp -o taken_back.ll
    keeps_loops 'own.cpp under -ffinite-loops -fno-finite-loops' taken_back.ll
    "$CPPL" -std=c++20 "${generated[@]}" -ffinite-loops ending.cpp -o asked.ll
    ends_loops 'ending.cpp under -ffinite-loops' asked.ll
    # The option is no unused one, which -Werror would make an error, where
    # nothing is generated.
    "$CPPL" -std=c++20 -Werror -fsyntax-only own.cpp 2> syntax.err ||
        { cat syntax.err >&2; fail "own.cpp was refused under -Werror -fsyntax-only"; }
}

# places: a unit that has such loops from a header alone, and one where the
# function passes through an unsafe block as well.
places() {
    own_directory places
    cat > includes.cpp <<'CPP'
#include "steps.hpp"
template unsigned stepped_template<unsigned>(unsigned);
template struct Wheel<unsigned>;
unsigned ordinary(unsigned n) {
    return stepped_inline(n);
}
CPP
    "$CPPL" -std=c++20 "${generated[@]}" includes.cpp -o includes.ll
    keeps_loops 'a unit whose loops stand in its header' includes.ll
    cat > beside.cpp <<'CPP'
verified unsigned beside(unsigned n)
    ensures (result == 1u)
{
    unsafe {
        static_cast<void>(n);
    }
    while (n != 0u) {
        n = n - 2u;
    }
    return 1u;
}
CPP
    "$CPPL" -std=c++20 "${generated[@]}" beside.cpp -o beside.ll
    keeps_loops 'a function with a loop beside an unsafe block' beside.ll
}

# imported: the loop stands in another unit, and the contract of its function
# comes from that unit's interface.
imported() {
    own_directory imported
    cat > provider.cpp <<'CPP'
verified unsigned reach(unsigned n)
    ensures (result == 1u && n % 2u == 0u)
{
    unsigned i = 0u;
    while (i != n)
        invariant (i % 2u == 0u)
    {
        i = i + 2u;
    }
    return 1u;
}
CPP
    cat > client.cpp <<'CPP'
#include <cstdio>
verified unsigned reach(unsigned n)
    ensures (result == 1u && n % 2u == 0u);
verified unsigned calls_reach(unsigned n)
    ensures (result == 1u && n % 2u == 0u)
{
    return reach(n);
}
int main(int argc, char**) {
    std::printf("returned %u\n", calls_reach(argc == 1 ? 4u : 3u));
}
CPP
    "$CPPL" -std=c++20 -O2 -w -c provider.cpp -o provider.o --cppl-emit-interface=provider.cppli
    "$CPPL" -std=c++20 "${generated[@]}" client.cpp -o client.ll --cppl-import-interface=provider.cppli
    keeps_loops 'a unit that calls a function of another' client.ll
    # A contract that is imported and rests on nothing here is not compiled here.
    cat > declares.cpp <<'CPP'
verified unsigned reach(unsigned n)
    ensures (result == 1u && n % 2u == 0u);
unsigned ordinary(unsigned n) {
    return reach(n);
}
CPP
    "$CPPL" -std=c++20 "${generated[@]}" declares.cpp -o declares.ll --cppl-import-interface=provider.cppli
    ends_loops 'a unit that only declares a function of another' declares.ll
    # Compiled and linked by one command, which checks the record it relies on.
    "$CPPL" -std=c++20 -O2 -w client.cpp provider.o -o client --cppl-import-interface=provider.cppli
    returns 'returned 1' ./client
    runs_on ./client odd
    # And a unit with loops of its own, linked in the same way.
    "$CPPL" -std=c++20 -O2 -w own.cpp provider.o -o own --cppl-import-interface=provider.cppli
    returns 'while returned 1 for 4' ./own while 4
    runs_on ./own while 3
}

# modules: a function that a module exports and its own unit alone compiles.
modules() {
    own_directory modules
    cat > importer.cpp <<'CPP'
#include <cstdio>
import plain_interface;
int main(int argc, char**) {
    std::printf("returned %u\n", reach(argc == 1 ? 4u : 3u));
}
CPP
    "$CPPL" -std=c++20 -O2 -w -c plain_interface.cpp -Xclang -emit-module-interface -o plain_interface.pcm
    "$CPPL" -std=c++20 -O2 -w -c plain_interface.cpp -o plain_interface.o
    "$CPPL" -std=c++20 -O2 -w -fprebuilt-module-path=. -c importer.cpp -o importer.o
    "$CPPL" importer.o plain_interface.o -o importer
    returns 'returned 1' ./importer
    runs_on ./importer odd
}

cases_begin "$run/cases"
for standard in c++17 c++20 c++23 c++26; do
    case_run units "$standard"
done
case_run programs
case_run commands
case_run places
case_run imported
case_run modules
cases_end
# Each form runs the programs that the case `programs` has built.
cases_begin "$run/forms"
forms=0
for name in while for do bare lambda caller inline template member; do
    case_run form "$name"
    forms=$((forms + 1))
done
cases_end

echo "none of $forms forms of a loop that does not end returns, and a unit whose loops end is compiled as Clang compiles it"
