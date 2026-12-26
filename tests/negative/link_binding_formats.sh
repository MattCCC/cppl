#!/usr/bin/env bash
# SPEC: BIND-001, BIND-005, BIND-006
# TRUST.md TCB-BIND-002
#
# Contract evidence bound in each object format a native toolchain writes
# (RFC 0032 CLI-030): ELF, Mach-O and COFF objects of fixtures/link_binding/,
# each compiled for a target of its format, on any host. A link cppl drives is
# validated before the native linker runs, so what validation decides it
# decides on every host, whether or not that host links the format. In
# c++17, c++20, c++23 and c++26, for each format:
#
#   - the interface binds each record to the symbol Clang gives the function
#     for the target; the inline capped, which an ELF or Mach-O object defines
#     weakly and a COFF object in a COMDAT section, has no record; nor has an
#     instantiation of a template, implicit or explicit, while an explicit
#     specialization of it has one;
#   - the intact link is validated, every record bound: whether the native
#     link then runs is the host's, and is not decided here;
#   - a proven function defined weakly has no record, and a record bound to
#     a symbol its object defines only weakly, or as data, is refused: llvm-nm
#     writes a Mach-O weak definition as code, and it is read as weak all the
#     same;
#   - another input defining a bound symbol, as weakly, is refused.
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
run=$(mktemp -d "$WORK/link-binding-formats.XXXXXX")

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

reseal() {
    sed '$d' "$1" | sed "$3" > "$2.body"
    cmp -s <(sed '$d' "$1") "$2.body" && fail "the edit $3 changed nothing"
    { cat "$2.body"; printf 'checksum %s\n' "$(sha256 < "$2.body")"; } > "$2"
}

# refused <name> <pattern> <cppl arguments...>: validation refuses the link,
# which writes no <name>.bin, and says why, matching <pattern>.
refused() {
    local name="$1" pattern="$2"
    shift 2
    if "$CPPL" "$@" -o "$name.bin" > "$name.out" 2> "$name.err"; then
        fail "accepted what must be refused: $name"
    fi
    [ ! -e "$name.bin" ] || fail "$name.bin was written"
    grep -Eq -- "$pattern" "$name.err" || { cat "$name.err" >&2; fail "$name was refused, but not because: $pattern"; }
}

imports=(--cppl-import-interface=bounded.cppli --cppl-import-interface=relay.cppli
    --cppl-import-interface=client.cppli)

in_format() {
    local format="$1" target="$2" standard="$3" bounded_add
    bounded_add=$(format_symbol "$format" bounded_add)
    mkdir "$run/$format-$standard"
    cp "$FIXTURES"/link_binding/* "$run/$format-$standard/"
    cd "$run/$format-$standard"
    local compile=("-std=$standard" "--target=$target")
    "$CPPL" "${compile[@]}" -c bounded.cpp -o bounded.o --cppl-emit-interface=bounded.cppli
    "$CPPL" "${compile[@]}" -c relay.cpp -o relay.o --cppl-import-interface=bounded.cppli \
        --cppl-emit-interface=relay.cppli
    "$CPPL" "${compile[@]}" -c client.cpp -o client.o --cppl-import-interface=bounded.cppli \
        --cppl-import-interface=relay.cppli --cppl-emit-interface=client.cppli
    "$CLANG" "${compile[@]}" -c interposer.cpp -o interposer.o 2> interposer.err

    # SPEC: BIND-001 -- each record bound to the target's own symbol, and no
    # record of the inline capped.
    local function
    for function in bounded_add halve capped_sum; do
        grep -Fqx "linkage $(format_symbol "$format" "$function")" bounded.cppli ||
            fail "$function is not bound to its $format symbol ($standard)"
    done
    [ "$(grep -c '^entry ' bounded.cppli)" = 3 ] || fail "bounded recorded other than three contracts ($format, $standard)"
    ! grep -q '^entry c:@F@capped#i#$' bounded.cppli || fail "a record of the inline capped was written ($format)"

    # SPEC: BIND-001 -- clamp_to<2u>, instantiated where within_two uses it,
    # and clamp_to<8u>, instantiated explicitly, have no record; the explicit
    # specialization clamp_to<4u> has one. A COFF object defines all three as
    # code, so only Clang's reading of the declarations separates them.
    "$CPPL" "${compile[@]}" -c instances.cpp -o instances.o --cppl-emit-interface=instances.cppli
    grep -Fqx 'entry c:@F@clamp_to<#Vi4>#i#' instances.cppli ||
        fail "the explicit specialization clamp_to<4u> has no record ($format, $standard)"
    grep -Fqx 'entry c:@F@within_two#i#' instances.cppli || fail "within_two has no record ($format, $standard)"
    [ "$(grep -c '^entry ' instances.cppli)" = 2 ] ||
        fail "a record of an instantiation of clamp_to was written ($format, $standard)"

    # SPEC: BIND-001 -- fallback, defined weakly, has no record, though a
    # Mach-O object lists it as code.
    "$CPPL" "${compile[@]}" -c replaceable.cpp -o replaceable.o --cppl-emit-interface=replaceable.cppli
    ! grep -q '^entry ' replaceable.cppli || fail "a record of the weakly defined fallback was written ($format)"

    # The intact link is validated, every record bound, before the native
    # linker runs, which this host may not have for the format.
    "$CPPL" "--target=$target" client.o relay.o bounded.o -o intact.bin "${imports[@]}" --cppl-trust-report \
        > intact.report 2> intact.err || true
    grep -Eq '^Records bound: +5$' intact.report || { cat intact.report intact.err >&2; fail "the intact $format link was not validated ($standard)"; }
    ! grep -q 'BIND-004' intact.err || fail "the intact $format link was refused ($standard)"

    # BIND-006. No second definition of bounded_add is needed to redirect
    # the call at load time. Check an object and an unbound archive too.
    if [ "$format" = apple ]; then
        "$CLANG" "${compile[@]}" -c macho_interpose.cpp -o redirect.o
        "$CPPL" --emit-static-lib redirect.o -o redirect.a
        head -c 32 redirect.o > truncated.o
        refused truncated "Mach-O load commands cannot be read whole" "--target=$target" \
            client.o relay.o bounded.o truncated.o "${imports[@]}"
        local input inputs=(redirect.o redirect.a)
        if [ "$native_host" = apple ]; then
            "$CLANG" "--target=$target" -dynamiclib -undefined dynamic_lookup redirect.o -o redirect.dylib
            inputs+=(redirect.dylib)
        fi
        for input in "${inputs[@]}"; do
            refused "$input" "Mach-O interposition section" "--target=$target" \
                client.o relay.o bounded.o "$input" "${imports[@]}" --cppl-trust-report
            ! grep -q 'Implementation binding: *validated' "$input.out" || fail "validated $input"
        done
    fi

    # SPEC: BIND-005 -- bounded's records bound to interposer.o, which defines
    # bounded_add weakly.
    reseal bounded.cppli weakly.cppli "s/$(sha256 < bounded.o)/$(sha256 < interposer.o)/g"
    refused weak_symbol "the record of 'bounded_add' in 'weakly\\.cppli' is bound to the symbol '$(native_pattern "$bounded_add")', which 'interposer\\.o' does not define once, as code" \
        "--target=$target" client.o relay.o interposer.o --cppl-import-interface=weakly.cppli \
        --cppl-import-interface=relay.cppli --cppl-import-interface=client.cppli

    # SPEC: BIND-005 -- the record of bounded_add bound to the data
    # fallback_calls of replaceable.o.
    reseal bounded.cppli data.cppli "s/$(sha256 < bounded.o)/$(sha256 < replaceable.o)/g;s/^linkage $bounded_add\$/linkage $(format_symbol "$format" fallback_calls)/"
    refused data_symbol "the record of 'bounded_add' in 'data\\.cppli' is bound to the symbol '$(native_pattern "$(format_symbol "$format" fallback_calls)")', which 'replaceable\\.o' does not define once, as code" \
        "--target=$target" client.o relay.o replaceable.o --cppl-import-interface=data.cppli \
        --cppl-import-interface=relay.cppli --cppl-import-interface=client.cppli

    # SPEC: BIND-006 -- interposer.o defines bounded_add too.
    refused interposed "the record of 'bounded_add' in 'bounded\\.cppli' is bound to the symbol '$(native_pattern "$bounded_add")' of 'bounded\\.o', and 'interposer\\.o' defines it too, so the link may bind it there" \
        "--target=$target" client.o relay.o bounded.o interposer.o "${imports[@]}"
}

cases_begin "$run/cases"
for standard in c++17 c++20 c++23 c++26; do
    case_run in_format elf x86_64-unknown-linux-gnu "$standard"
    case_run in_format apple x86_64-apple-macosx13.0.0 "$standard"
    case_run in_format windows x86_64-pc-windows-msvc "$standard"
done
cases_end
echo "each object format's records are bound to its own symbols, and weak and second definitions are refused in each"
