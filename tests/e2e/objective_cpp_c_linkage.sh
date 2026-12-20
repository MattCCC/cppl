#!/usr/bin/env bash
# RFC 0032: CLI-013, CLI-029
#
# Verified functions with C linkage, in a C++ unit and in an Objective-C++
# unit, are the native functions the same source makes without its C++L: each
# unit is the code plain Clang makes of its hand-erased reference, with the
# same symbols, bindings and visibility, the hidden one included, and the same
# layout of the structure passed by value. Each contract is proven at its
# definition. A C program, with no C++L, links with the C++ unit's object and
# runs as it does with the native one, as an unchecked caller passing an
# argument a precondition rules out; it finds the structure laid out as the
# defining unit has it.
#
# checked.cpp takes its functions' C linkage from the block in its header.
# spelled.cpp gives each its own linkage specification: `extern "C"` before a
# definition, before a declaration with the contract, with a GNU attribute and
# through a macro, and `extern "C++"`, whose function keeps its mangled name.
# It is compiled as C++ and as Objective-C++, and called from C the same way.
# exported.h is shared with C: its verified declaration has `extern "C"` where
# C++ reads it and a visibility attribute. Its erased form declares the function
# for a C caller, and exported.cpp proves the contract the declaration states.
#
# The Objective-C++ unit's object is compared here, and linked into programs,
# and called from Objective-C, by e2e/objective_cpp_programs.sh, which needs an
# Objective-C runtime.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/objective_cpp"
WORK="$3"
CLANG="$4"
LINKAGE="$FIXTURES/c_linkage"
# shellcheck source=../support/equivalence.sh
source "$(dirname "$0")/../support/equivalence.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/objective-cpp-c-linkage.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

# The symbol lister Clang's own toolchain has, or the system's.
symbols_tool=$("$CLANG" -print-prog-name=llvm-nm)
if [ ! -x "$symbols_tool" ]; then
    symbols_tool=$(command -v llvm-nm || command -v nm || true)
fi
[ -n "$symbols_tool" ] || fail "no llvm-nm or nm to list the symbols of an object with"

# symbols <output> <object>: the object's symbols, each with its kind, which
# tells a defined global from a local and an undefined one.
symbols() {
    "$symbols_tool" "$2" | sed 's/^[0-9a-fA-F]* *//' | sort > "$1"
    [ -s "$1" ] || fail "no symbols were listed for $2"
}

# Whether the object format has symbol visibility: COFF, on Windows, has none.
case "$(uname -s)" in
    MINGW* | MSYS* | CYGWIN*) visibility=false ;;
    *) visibility=true ;;
esac

# twin <what> <standard> <name> <source> <reference> <hidden> <global>...:
# compiles <source> with cppl and <reference> with Clang, each copied to <name>
# in a directory of its own, at -O0 and -O2, and fails unless the assembly, and
# so every symbol, visibility directive and layout constant, and the symbols of
# the objects are the same. Each <global> is then a defined global symbol with
# its unmangled name, and <hidden> one that is hidden.
twin() {
    local what="$1" standard="$2" name="$3" source="$4" reference="$5" hidden="$6"
    shift 6
    local left="$run/$what-$standard/cppl" right="$run/$what-$standard/native" level
    mkdir -p "$left" "$right"
    cp "$source" "$left/$name"
    cp "$reference" "$right/$name"
    for level in -O0 -O2; do
        (cd "$left" && assembly "code$level" "$CPPL" "-std=$standard" "$level" -I "$FIXTURES" -I "$LINKAGE" "$name")
        (cd "$right" && assembly "code$level" "$CLANG" "-std=$standard" "$level" -I "$FIXTURES" -I "$LINKAGE" "$name")
        same_code "$what in $standard at $level" "$left/code$level" "$right/code$level"
        (cd "$left" && "$CPPL" "-std=$standard" "$level" -I "$FIXTURES" -I "$LINKAGE" -c "$name" -o "object$level.o")
        (cd "$right" && "$CLANG" "-std=$standard" "$level" -I "$FIXTURES" -I "$LINKAGE" -c "$name" -o "object$level.o")
        symbols "$left/symbols$level" "$left/object$level.o"
        symbols "$right/symbols$level" "$right/object$level.o"
        if ! cmp -s "$left/symbols$level" "$right/symbols$level"; then
            diff "$left/symbols$level" "$right/symbols$level" >&2 || true
            fail "$what in $standard at $level: the symbols differ from native compilation"
        fi
    done
    # Each C-linkage function keeps its unmangled name, defined and global; the
    # hidden one is hidden in both.
    local function
    for function in "$hidden" "$@"; do
        grep -Eq "^T _?$function\$" "$left/symbols-O0" || fail "$what: '$function' is not a defined global symbol"
    done
    if [ "$visibility" = true ]; then
        grep -Eq "^[[:space:]]*\\.(hidden|private_extern)[[:space:]]+_?$hidden([[:space:]]|\$)" "$left/code-O0" ||
            fail "$what: '$hidden' is not hidden"
    fi
}

# proven <report> <count>: <count> function contracts proven, and nothing
# unresolved or trusted.
proven() {
    if ! grep -Eq "^Function contracts proven: +$2$" "$1" || ! grep -Eq '^Unresolved obligations: +0$' "$1" ||
        ! grep -Eq '^Trusted solvers: +0$' "$1" || ! grep -Eq '^Trusted external axioms: +0$' "$1"; then
        cat "$1" >&2
        fail "expected $2 function contracts proven and nothing unresolved or trusted in $1"
    fi
}

expected='0 5 -1 42 42 layout same'
spelled_expected='0 5 -1 42 7 7 20'

for standard in c++17 c++20 c++23 c++26; do
    out="$run/$standard"
    mkdir -p "$out"

    # The contracts are checked where the functions are defined.
    "$CPPL" "-std=$standard" -I "$FIXTURES" -I "$LINKAGE" -c "$LINKAGE/checked.cpp" -o "$out/checked.o" \
        --cppl-trust-report > "$out/checked.report"
    proven "$out/checked.report" 3
    "$CPPL" "-std=$standard" -I "$FIXTURES" -I "$LINKAGE" -c "$LINKAGE/checked.mm" -o "$out/checked-mm.o" \
        --cppl-trust-report > "$out/checked-mm.report"
    proven "$out/checked-mm.report" 3

    # Symbols, visibility and layout are native compilation's.
    twin checked.cpp "$standard" checked.cpp "$LINKAGE/checked.cpp" "$LINKAGE/checked.reference.cpp" \
        linkage_hidden_twice linkage_clamp linkage_end linkage_layout
    twin checked.mm "$standard" checked.mm "$LINKAGE/checked.mm" "$LINKAGE/checked.reference.mm" \
        linkage_hidden_twice linkage_clamp linkage_end linkage_layout

    # A C caller, with no C++L, links with the verified object and with the
    # native one, and each runs as the other.
    "$CLANG" -x c -std=c11 -I "$LINKAGE" -c "$LINKAGE/caller.c" -o "$out/caller.o"
    "$CLANG" "-std=$standard" -I "$LINKAGE" -c "$LINKAGE/checked.reference.cpp" -o "$out/native.o"
    "$CLANG" "$out/caller.o" "$out/checked.o" -o "$out/from-c"
    "$CLANG" "$out/caller.o" "$out/native.o" -o "$out/from-c-native"
    for program in "$out/from-c" "$out/from-c-native"; do
        output=$("$program")
        [ "$output" = "$expected" ] || fail "$program printed '$output', not '$expected'"
    done

    # Each function states its own linkage, in C++ and in Objective-C++.
    "$CPPL" "-std=$standard" -I "$LINKAGE" -c "$LINKAGE/spelled.cpp" -o "$out/spelled.o" \
        --cppl-trust-report > "$out/spelled.report"
    proven "$out/spelled.report" 5
    cp "$LINKAGE/spelled.cpp" "$out/spelled.mm"
    "$CPPL" "-std=$standard" -I "$LINKAGE" -c "$out/spelled.mm" -o "$out/spelled-mm.o" \
        --cppl-trust-report > "$out/spelled-mm.report"
    proven "$out/spelled-mm.report" 5
    for name in spelled.cpp spelled.mm; do
        twin "$name" "$standard" "$name" "$LINKAGE/spelled.cpp" "$LINKAGE/spelled.reference.cpp" \
            spelled_hidden_twice spelled_clamp spelled_exported spelled_declared spelled_through_mangled
        # `extern "C++"` keeps the C++ name, mangled.
        if grep -Eq '^T _?spelled_mangled$' "$run/$name-$standard/cppl/symbols-O0" ||
            ! grep -Eq '^T .*spelled_mangled' "$run/$name-$standard/cppl/symbols-O0"; then
            fail "$name in $standard: 'spelled_mangled' does not keep its C++ linkage"
        fi
    done
    "$CLANG" -x c -std=c11 -I "$LINKAGE" -c "$LINKAGE/spelled_caller.c" -o "$out/spelled_caller.o"
    "$CLANG" "-std=$standard" -I "$LINKAGE" -c "$LINKAGE/spelled.reference.cpp" -o "$out/spelled-native.o"
    "$CLANG" "$out/spelled_caller.o" "$out/spelled.o" -o "$out/spelled-from-c"
    "$CLANG" "$out/spelled_caller.o" "$out/spelled-native.o" -o "$out/spelled-from-c-native"
    for program in "$out/spelled-from-c" "$out/spelled-from-c-native"; do
        output=$("$program")
        [ "$output" = "$spelled_expected" ] || fail "$program printed '$output', not '$spelled_expected'"
    done

    # A header shared with C states the linkage and the contract.
    mkdir -p "$out/erased"
    "$CPPL" "--cppl-emit-erased-header=$out/erased/exported.h" "$LINKAGE/exported.h" "-std=$standard"
    "$CLANG" -x c -std=c11 -E -P "$out/erased/exported.h" -o "$out/exported.read"
    grep -q 'int exported_twice(int value)' "$out/exported.read" ||
        fail "$standard: the erased exported.h does not declare exported_twice"
    if grep -Ewq 'verified|expects|ensures' "$out/exported.read"; then
        fail "$standard: C++L is left in the erased exported.h"
    fi
    "$CPPL" "-std=$standard" -I "$LINKAGE" -c "$LINKAGE/exported.cpp" -o "$out/exported.o" \
        --cppl-trust-report > "$out/exported.report"
    proven "$out/exported.report" 1
    symbols "$out/exported.symbols" "$out/exported.o"
    grep -Eq '^T _?exported_twice$' "$out/exported.symbols" || fail "$standard: 'exported_twice' is not a C symbol"
    # The caller is beside the erased header, which it then includes.
    cp "$LINKAGE/exported_caller.c" "$out/erased/exported_caller.c"
    "$CLANG" -x c -std=c11 -c "$out/erased/exported_caller.c" -o "$out/exported_caller.o"
    "$CLANG" "$out/exported_caller.o" "$out/exported.o" -o "$out/exported-from-c"
    output=$("$out/exported-from-c")
    [ "$output" = 42 ] || fail "$out/exported-from-c printed '$output', not '42'"
done

echo "C-linkage verified functions, given it by their header or their own specification: native symbols, visibility and layout, called from C"
