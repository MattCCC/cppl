#!/usr/bin/env bash
# SPEC: DECLCOVER-031, MEM-036, MEM-058, TUBOUND-004, STDOBL-043
#
# Definitions under a symbol that the native compiler takes for the library's or
# its own, and claims that rest on a function with such a symbol. What decides
# is the symbol of the object file: a label, a pragma, a language linkage, an
# alias and the attribute `used` each give one. Every definition is refused
# where it stands, in a unit with C++L and under the strict memory profile in
# one without, and an imported contract is refused at the import. The accepted
# programs are in e2e/own_symbols.sh.
set -euo pipefail
CPPL="$1"
FIXTURES="$2/negative/taken_symbols"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/taken-symbols.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || head -c 20000 "$2" >&2
    exit 1
}

sha256() {
    if command -v sha256sum > /dev/null 2>&1; then
        sha256sum | cut -d' ' -f1
    else
        shasum -a 256 | cut -d' ' -f1
    fi
}

# refused <fixture> [option...]: the fixture is refused with exactly the errors
# read from stdin, each a place, what is refused and the reason, and no object
# is written.
refused() {
    local fixture="$1" log="$run/$1.log" count=0 place what reason
    shift
    if "$CPPL" "$@" -c "$FIXTURES/$fixture.cpp" -o "$run/$fixture.o" > "$log" 2>&1; then
        fail "$fixture was accepted" "$log"
    fi
    [ ! -e "$run/$fixture.o" ] || fail "$fixture was refused, but wrote an object"
    while IFS='|' read -r place what reason; do
        count=$((count + 1))
        grep -qF -- "$fixture.cpp:$place: error [unsupported-semantics]: $what has a symbol that is not the program's to give: $reason" \
            "$log" || fail "$fixture: no error at $place for $what" "$log"
    done
    [ "$(grep -c 'error \[' "$log")" = "$count" ] || fail "$fixture has other errors than the $count expected" "$log"
}

for standard in c++17 c++26; do
    refused functions "-std=$standard" <<'EXPECTED'
9:14|verified function 'ffs'|the compiler takes a function with the symbol 'ffs' for the library's; give it another name or C++ linkage (SPEC.md DECLCOVER-031)
15:5|function 'isdigit'|C++ reserves the symbol 'isdigit' to the C library ([extern.names]) and the compiler takes what has it for the library's; give it another name or C++ linkage, or define it in a translation unit without C++L (SPEC.md DECLCOVER-031)
20:6|function 'bzero'|the compiler itself calls what has the symbol 'bzero'
22:6|function '__cxa_pure_virtual'|C++ reserves the symbol '__cxa_pure_virtual' to the implementation ([lex.name])
26:16|function 'strnlen'|the compiler takes a function with the symbol 'strnlen' for the library's
32:35|function 'memset'|C++ reserves the symbol 'memset' to the C library
35:35|function 'memcpy'|C++ reserves the symbol 'memcpy' to the C library
38:35|function 'memmove'|C++ reserves the symbol 'memmove' to the C library
44:35|function 'bcopy'|the compiler takes a function with the symbol 'bcopy' for the library's
49:16|function 'bank::access'|the compiler takes a function with the symbol 'access' for the library's
58:7|function 'operator new'|the compiler itself calls what has the symbol '_Znwm', as the library's or its own; define it in a translation unit without C++L (SPEC.md DECLCOVER-031)
63:6|function 'operator delete'|the compiler itself calls what has the symbol '_ZdlPv'
EXPECTED
    refused labels "-std=$standard" <<'EXPECTED'
8:5|verified function 'lowest'|the compiler takes a function with the symbol 'ffs' for the library's; give it another assembler label (SPEC.md DECLCOVER-031)
17:5|function 'checked'|the compiler takes a function with the symbol 'access' for the library's
22:9|function 'Cursor::unlinked'|the compiler takes a function with the symbol 'unlink' for the library's
30:3|function 'first'|the compiler takes a function with the symbol 'strnlen' for the library's
39:5|function 'hidden'|the compiler takes a function with the symbol 'toascii' for the library's
45:16|function 'renamed'|the compiler takes a function with the symbol 'isascii' for the library's
51:19|function 'round'|the compiler takes a function declared as 'round' with C linkage for the library's, whatever its symbol
58:5|function 'bank_scaled'|C++ gives the symbol '_Z6scaledi' to another declaration, whose uses then reach this one
63:12|function 'compared'|C++ reserves the symbol 'strncmp' to the C library
EXPECTED
    refused variables "-std=$standard" <<EXPECTED
12:10|variable 'bzero'|the compiler itself calls what has the symbol 'bzero', as the library's or its own; give it another name, or declare it 'static' or in a namespace (SPEC.md DECLCOVER-031)
15:10|variable 'round'|C++ reserves the symbol 'round' to the C library
19:10|variable '_Znwm'|the compiler itself calls what has the symbol '_Znwm'
20:10|variable 'given'|the compiler itself calls what has the symbol '_ZdlPv'
24:10|variable 'bank::memcmp'|C++ reserves the symbol 'memcmp' to the C library
25:39|variable 'bank::memmove'|C++ reserves the symbol 'memmove' to the C library
32:17|variable 'Table::cells'|C++ reserves the symbol 'memcpy' to the C library
35:21|variable 'counted::count'|C++ reserves the symbol 'memset' to the C library
40:10|variable 'kept'|C++ reserves the symbol 'free' to the C library
44:21|variable '(lambda at $FIXTURES/variables.cpp:43:16)::operator()::last'|C++ reserves the symbol 'malloc' to the C library
EXPECTED
    # The contracts of another unit, which the calls here would rest on.
    refused declared "-std=$standard" <<'EXPECTED'
6:14|verified function 'access'|the compiler takes a function with the symbol 'access' for the library's
11:14|verified function 'removed'|the compiler takes a function with the symbol 'unlink' for the library's
EXPECTED
    # Mach-O has no aliases, so these are read for a target that has them.
    refused aliases "-std=$standard" --target=x86_64-unknown-linux-gnu <<'EXPECTED'
12:6|function 'bzero'|the compiler itself calls what has the symbol 'bzero'
18:6|function 'bcopy'|the compiler takes a function with the symbol 'bcopy' for the library's
21:17|variable 'memset'|C++ reserves the symbol 'memset' to the C library
EXPECTED
done

# No option gives the program one of these symbols back: -fno-builtin and
# -ffreestanding take the names from the front end alone, and the code generator
# still calls the functions it needs.
for option in -fno-builtin -fno-builtin-ffs -ffreestanding -O0; do
    refused functions -std=c++20 "$option" <<'EXPECTED'
9:14|verified function 'ffs'|the compiler takes a function with the symbol 'ffs' for the library's
15:5|function 'isdigit'|C++ reserves the symbol 'isdigit' to the C library
20:6|function 'bzero'|the compiler itself calls what has the symbol 'bzero'
22:6|function '__cxa_pure_virtual'|C++ reserves the symbol '__cxa_pure_virtual' to the implementation ([lex.name])
26:16|function 'strnlen'|the compiler takes a function with the symbol 'strnlen' for the library's
32:35|function 'memset'|C++ reserves the symbol 'memset' to the C library
35:35|function 'memcpy'|C++ reserves the symbol 'memcpy' to the C library
38:35|function 'memmove'|C++ reserves the symbol 'memmove' to the C library
44:35|function 'bcopy'|the compiler takes a function with the symbol 'bcopy' for the library's
49:16|function 'bank::access'|the compiler takes a function with the symbol 'access' for the library's
58:7|function 'operator new'|the compiler itself calls what has the symbol '_Znwm'
63:6|function 'operator delete'|the compiler itself calls what has the symbol '_ZdlPv'
EXPECTED
done

# A model states what the library's function returns, so a function the program
# declares or defines under the name has none, in namespace std either.
for fixture in own_abs own_std; do
    if "$CPPL" -std=c++20 -ffp-contract=off -fsyntax-only "$FIXTURES/$fixture.cpp" > "$run/$fixture.log" 2>&1; then
        fail "$fixture was accepted" "$run/$fixture.log"
    fi
done
grep -qF "own_abs.cpp:7:14: error [unsupported-semantics]: verified function 'magnitude'" "$run/own_abs.log" ||
    fail "own_abs has no error for 'magnitude'" "$run/own_abs.log"
for name in nonnegative magnitude least; do
    grep -Eq "own_std.cpp:[0-9:]+ error \[[a-z-]+\]: .*'$name" "$run/own_std.log" ||
        fail "own_std has no error for '$name'" "$run/own_std.log"
done

# The strict memory profile asks the same of a unit without C++L. Without the
# profile nothing is claimed of such a unit, and it is compiled as it stands.
"$CPPL" -std=c++20 -c "$FIXTURES/plain.cpp" -o "$run/plain.o" > "$run/plain.log" 2>&1 ||
    fail "a unit without C++L is refused without a profile" "$run/plain.log"
if "$CPPL" -std=c++20 --cppl-profile=memory-safe-strict -c "$FIXTURES/plain.cpp" -o "$run/strict.o" > "$run/strict.log" 2>&1; then
    fail "the strict profile accepts definitions under taken symbols" "$run/strict.log"
fi
for name in ffs lowest bzero count; do
    grep "'[a-z:()]*$name'" "$run/strict.log" | { grep -qF "it has a symbol that is not the program's to give" && cat > /dev/null; } ||
        fail "the strict profile does not name '$name' and its symbol" "$run/strict.log"
done

# An interface that records a contract under such a symbol, as one of an earlier
# release can: the entry is refused where it is read, whether or not the unit
# declares the function.
cat > "$run/provider.cpp" << 'CPP'
extern "C" verified int bank_changed(unsigned& state)
    ensures (state == 7u)
{
    state = 7u;
    return 0;
}
CPP
cat > "$run/client.cpp" << 'CPP'
verified unsigned kept(unsigned x)
    ensures (result == x)
{
    return x;
}
CPP
"$CPPL" -std=c++20 -c "$run/provider.cpp" -o "$run/provider.o" "--cppl-emit-interface=$run/provider.cppli" \
    > "$run/provider.log" 2>&1 || fail "the provider is refused" "$run/provider.log"
"$CPPL" -std=c++20 -c "$run/client.cpp" -o "$run/client.o" "--cppl-import-interface=$run/provider.cppli" \
    > "$run/client.log" 2>&1 || fail "the untouched interface is refused" "$run/client.log"
sed '$d' "$run/provider.cppli" | sed -E 's/^( *linkage _?)bank_changed$/\1access/' > "$run/edited.body"
grep -Eq '^ *linkage _?access$' "$run/edited.body" || fail "the interface has no linkage to edit" "$run/provider.cppli"
{ cat "$run/edited.body"; printf 'checksum %s\n' "$(sha256 < "$run/edited.body")"; } > "$run/edited.cppli"
if "$CPPL" -std=c++20 -c "$run/client.cpp" -o "$run/edited.o" "--cppl-import-interface=$run/edited.cppli" \
    > "$run/edited.log" 2>&1; then
    fail "a contract recorded under the symbol 'access' is imported" "$run/edited.log"
fi
grep -qF "records a contract of 'bank_changed' that no call can rest on: its symbol is not the program's to give: the compiler takes a function with the symbol 'access' for the library's" \
    "$run/edited.log" || fail "the import does not name the function and its symbol" "$run/edited.log"
