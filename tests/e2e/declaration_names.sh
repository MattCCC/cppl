#!/usr/bin/env bash
# SPEC: TEMPLATE-001, TEMPLATE-003, DECLCOVER-015, DECLCOVER-016, BIND-001, BIND-003, BIND-005, ERASE-003
#
# Declarations Clang gives one USR are declarations of their own
# (`fixtures/declaration_names.cpp`, `fixtures/declaration_names_constrained.cpp`):
# two overloads told apart by an `enable_if` attribute, the specializations of
# one template for two closure types and for two local classes of one name,
# and members and function templates told apart by a requires-clause. Each has
# its own contract and its own body, each contract is proven with nothing
# unresolved, a call is proven by the contract of the declaration it runs, the
# program prints what the contracts state, and the runtime program CPPL hands
# to Clang behaves the same. Two such overloads defined in a unit of their own
# are recorded in its interface under two names, each bound to the symbol it
# is linked as, and a unit that calls both is proven by those records, links
# with it and runs. What would be proven if one of each pair stood for both is
# refused by `negative/declaration_names.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/declaration-names.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

# A fixture, the standard it is read in, how many contracts it proves and what
# the program prints.
accept() {
    local name="$1" standard="$2" proven="$3" expected="$4"
    "$CPPL" "-std=$standard" "$FIXTURES/$name.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    local line
    for line in "Function contracts proven: +$proven" '  partial correctness only: +0' \
        'Unresolved obligations: +0' 'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "$name ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done

    local output
    output=$("$run/program")
    [ "$output" = "$expected" ] || fail "$name ($standard) printed '$output', expected '$expected'"

    # The runtime program is ordinary C++ and runs each declaration's own body.
    if grep -Eq '__cppl_|expects|ensures|[^[:alnum:]_](law|old|verified) ' "$run/runtime.cpp"; then
        fail "formal text reached the runtime program of $name ($standard)"
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    [ "$("$run/erased")" = "$output" ] || fail "the erased program of $name behaves differently ($standard)"
}

for standard in c++17 c++20 c++23 c++26; do
    # SPEC: TEMPLATE-001, TEMPLATE-003, DECLCOVER-015, DECLCOVER-016
    accept declaration_names "$standard" 10 '3 17 12 14'
done
for standard in c++20 c++23 c++26; do
    # SPEC: TEMPLATE-001, TEMPLATE-003, DECLCOVER-015, DECLCOVER-016
    accept declaration_names_constrained "$standard" 8 '2 1 3'
done

# SPEC: TEMPLATE-003, BIND-001, BIND-003, BIND-005 -- each overload is recorded
# under a name of its own: the first the unit meets under the USR by the USR,
# the next by the USR and the symbol it is linked as. Each record is bound to
# that symbol, and a call of another unit is proven by the record of the
# overload it links to.
cd "$run"
for standard in c++17 c++23; do
    "$CPPL" "-std=$standard" -c "$FIXTURES/declaration_names_provider.cpp" -o provider.o \
        --cppl-emit-interface=provider.cppli --cppl-trust-report > provider.report
    grep -Eq '^Function contracts proven: +2$' provider.report ||
        fail "the provider's two overloads are not both proven ($standard)"
    [ "$(grep -c '^entry ' provider.cppli)" = 2 ] || fail "the provider recorded other than two contracts ($standard)"
    grep -Eq '^entry c:@F@sign#I#$' provider.cppli || fail "the first overload is not recorded by its USR ($standard)"
    second=$(sed -n 's/^entry c:@F@sign#I#@linked@//p' provider.cppli)
    [ -n "$second" ] || fail "the second overload is not recorded by its USR and its symbol ($standard)"
    grep -Fqx "linkage $second" provider.cppli ||
        fail "the second overload is not bound to the symbol that names it ($standard)"
    [ "$(grep '^linkage ' provider.cppli | sort -u | wc -l)" -eq 2 ] ||
        fail "the two overloads are not bound to two symbols ($standard)"

    "$CPPL" "-std=$standard" -c "$FIXTURES/declaration_names_client.cpp" -o client.o \
        --cppl-import-interface=provider.cppli --cppl-emit-interface=client.cppli --cppl-trust-report > client.report
    grep -Eq '^Function contracts proven: +1$' client.report || fail "the client's contract is not proven ($standard)"
    grep -Eq '^Unresolved obligations: +0$' client.report || fail "the client leaves an obligation ($standard)"
    grep -Eq '^Implementation binding: +conditional; 2 imported contracts are relied on pending link validation' \
        client.report || fail "the client does not rely on the two records ($standard)"
    grep -Eq '^relies [0-9a-f]{64} c:@F@sign#I#$' client.cppli ||
        fail "the client does not name the record of the first overload ($standard)"
    grep -Fq " c:@F@sign#I#@linked@$second" client.cppli ||
        fail "the client does not name the record of the second overload ($standard)"

    "$CPPL" client.o provider.o -o program.bin --cppl-import-interface=provider.cppli \
        --cppl-import-interface=client.cppli --cppl-trust-report > link.report
    grep -Eq '^Records relied on: +2 ' link.report || fail "the link does not check the two records ($standard)"
    grep -Fq "contract of sign [c:@F@sign#I#@linked@$second], entry " link.report ||
        fail "the link does not bind the second overload's record ($standard)"
    grep -Fq "which defines '$second'" link.report ||
        fail "the second overload's record is not bound to its definition ($standard)"
    [ "$(./program.bin)" = 3 ] || fail "the linked program does not print what the contracts state ($standard)"
done
echo 'declarations of one USR told apart'
