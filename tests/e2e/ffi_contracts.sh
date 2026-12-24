#!/usr/bin/env bash
# SPEC: FFI-001, FFI-002, FFI-003, ABI-001, ABI-004, TU-004, CONTRACT-001, CONTRACT-002
# SPEC: TUBOUND-004, TUBOUND-005, TUBOUND-013, BIND-001, BIND-003, BIND-005
set -euo pipefail
vir="$CPPL_TOOL"
clang="$4"
examples=$(cd "$(dirname "$0")/../../tools/cppl-vir/examples" && pwd)
mkdir -p "$3"
work=$(mktemp -d "$3/ffi-contracts.XXXXXX")
cd "$work"
spec="$examples/ffi.json"
header="$examples/ffi.h"
caller="$2/interop/ffi_caller.c"

reject() {
    local reason="$1" rc=0
    shift
    "$vir" "$@" > error || rc=$?
    if [ "$rc" -ne 1 ] || ! grep -Fq '"success":false' error || ! grep -Fq "$reason" error ||
        grep -Eq '"status":"PROVEN"|"success":true' error; then
        cat error >&2
        exit 1
    fi
}

for language in c cpp; do
    flags=(-x c -std=c17)
    if [ "$language" = cpp ]; then
        flags=(-x c++ -std=c++20)
    fi
    source="input.$language"
    cp "$examples/ffi.c" "$source"
    "$vir" "ffi-$language" api.h "$spec" < "$header" > request
    "$vir" "ffi-$language" other.h "$spec" < "$header" > again
    cmp request again
    tr -d '\r\n' < request > canonical
    digest=$(cmake -E sha256sum canonical | cut -d' ' -f1)
    grep -Fq '"format":"cppl-ffi-1"' request
    if grep -Eq 'PROVEN|TRUSTED|"body"' request; then exit 1; fi
    "$vir" "lower-$language" "$source" "$spec" < "$source" > model
    "$vir" evidence < model > proof
    "$clang" --no-default-config "${flags[@]}" -nostdinc -Werror -O0 -c "$source" -o api.o
    "$clang" --no-default-config "${flags[@]}" -I"$examples" -Werror -c "$caller" -o caller.o
    # The link alone needs what a configuration file says of the system libraries.
    "$clang" caller.o api.o -o client
    ./client
    bind="bind-$language"
    args=("$source" "$spec" model proof api.o)
    "$vir" "$bind" --ffi request "${args[@]}" < "$source" > report
    grep -Eq '"ffi":\{"format":"cppl-ffi-1","digest":"[0-9a-f]{64}","caller":"UNVERIFIED"\}' report
    grep -Fq "\"digest\":\"$digest\"" report
    # Field order and whitespace are immaterial. The same canonical
    # request must yield the same digest and the same complete report.
    sed 's/"format":"cppl-ffi-1",//;s/^{/{ "format": "cppl-ffi-1", /' request > reordered
    "$vir" "$bind" --ffi reordered "${args[@]}" < "$source" > replay
    cmp report replay
    grep -Fq '"loadedImplementation":"UNVERIFIED"' report
    grep -Fq '"sourceCorrespondence":"UNVERIFIED"' report
    test "$(grep -o '"declarationKind":"function"' report | wc -l)" -eq 2
    grep -Fq '"status":"PROVEN"' report
    if [ "$(uname -s)" = Linux ]; then
        "$clang" --no-default-config -nostdlib -shared -Wl,--build-id=none,-z,defs api.o -o api.so
        "$vir" "$bind" --shared api.so --ffi request "${args[@]}" < "$source" > linked
        grep -Fq '"link":"REPRODUCED"' linked
        grep -Fq '"caller":"UNVERIFIED"' linked
        reject 'library differs' "$bind" --shared api.o --ffi request "${args[@]}" < "$source"
    fi

    reject 'prototypes only' "ffi-$language" api.h "$spec" < "$source"
    sed 's/"name": "echo"/"name": "echo", "trust": "trusted"/' "$spec" > different
    reject 'unexpected field' "ffi-$language" api.h different < "$header"
    sed 's/unsigned y)/unsigned y, ...)/' "$header" > changed.h
    reject 'non-variadic' "ffi-$language" api.h "$spec" < changed.h
    sed 's/unsigned y)/unsigned *y)/' "$header" > changed.h
    reject 'by-value' "ffi-$language" api.h "$spec" < changed.h
    if [ "$language" = cpp ]; then
        sed 's/);/) noexcept;/' "$header" > changed.h
        "$vir" ffi-cpp changed.h "$spec" < changed.h > changed
        reject 'mismatch for minimum' "$bind" --ffi changed "${args[@]}" < "$source"
    fi
    reject 'binding requires definitions' "$bind" --ffi request "${args[@]}" < "$header"
    reject 'object differs' "$bind" --ffi request "$source" "$spec" model proof model < "$source"
    reject 'regenerated source proof' "$bind" --ffi request "$source" "$spec" model model api.o < "$source"
    sed 's/unsigned long/unsigned long long/g' "$header" > changed.h
    "$vir" "ffi-$language" changed.h "$spec" < changed.h > changed
    reject 'mismatch for echo' "$bind" --ffi changed "${args[@]}" < "$source"
    sed 's/"le"/"ge"/g' "$spec" > different
    "$vir" "ffi-$language" api.h different < "$header" > changed
    reject 'mismatch for minimum' "$bind" --ffi changed "${args[@]}" < "$source"
    sed 's/"gt"/"ge"/g' "$spec" > different
    "$vir" "ffi-$language" api.h different < "$header" > changed
    reject 'mismatch for echo' "$bind" --ffi changed "${args[@]}" < "$source"
    sed 's/"symbol":"/"symbol":"other_/' request > changed
    reject 'mismatch for minimum' "$bind" --ffi changed "${args[@]}" < "$source"
    for edit in 's/cppl-ffi-1/cppl-ffi-0/' 's/"target":"/"target":"other-/' \
        's/"frontend":"/"frontend":"other-/' 's/"module":"/"module":"other_/' \
        's/"imports":{}/"imports":{"other":"pin"}/' \
        's/"verifier":"/"verifier":"0/' 's/^{/{"status":"PROVEN",/'; do
        sed "$edit" request > changed
        reject 'metadata mismatch' "$bind" --ffi changed "${args[@]}" < "$source"
    done
    sed 's/^{/{"format":"cppl-ffi-1",/' request > duplicate
    reject 'duplicate' "$bind" --ffi duplicate "${args[@]}" < "$source"
    printf '%s' '{"contracts":[]}' > empty
    reject 'inventory mismatch' "$bind" --ffi empty "${args[@]}" < "$source"
    printf '%s' '{"contracts":' > truncated
    reject 'error' "$bind" --ffi truncated "${args[@]}" < "$source"
done
