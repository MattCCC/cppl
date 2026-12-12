#!/usr/bin/env bash
# RFC 0032: CLI-029
#
# A linkage specification, `extern "C"` or `extern "C++"`, or a GNU
# attribute, before a C++L declaration that is erased from the program is
# refused by name: a law, a proof, a refinement type, a trusted law and a
# ghost have no linkage, symbol or attributes, and erasing one would leave the
# specification to the function declared after it. Nothing is left for Clang
# to misread as an unknown type name, in any supported standard. The
# verified functions such a specification does apply to are compiled and
# compared with native compilation by e2e/objective_cpp_c_linkage.sh.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/linkage-specification.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

refusal() {
    printf 'linkage_before_erased.cpp:%s: error [cppl-syntax]: a linkage specification or a GNU or Microsoft attribute cannot apply to %s\n' "$1" "$2"
}

expected=(
    "$(refusal 7:12 'a law')"
    "$(refusal 10:14 'a proof')"
    "$(refusal 16:12 'a refinement type')"
    "$(refusal 18:25 'a trusted law')"
    "$(refusal 21:12 'a ghost declaration')"
)

for standard in c++17 c++20 c++23; do
    log="$run/$standard.log"
    status=0
    "$CPPL" "-std=$standard" -c "$FIXTURES/linkage_before_erased.cpp" -o "$run/$standard.o" > "$log" 2>&1 ||
        status=$?
    [ "$status" -ne 0 ] || {
        cat "$log" >&2
        fail "$standard: C++L declarations after a linkage specification were accepted"
    }
    [ ! -e "$run/$standard.o" ] || fail "$standard: an object was produced"
    for diagnostic in "${expected[@]}"; do
        grep -qF -- "$diagnostic" "$log" || {
            cat "$log" >&2
            fail "$standard: not refused as expected: $diagnostic"
        }
    done
    # Each is refused once, by name, and nothing reaches Clang to be read as C++.
    count=$(grep -c 'error \[' "$log" || true)
    [ "$count" -eq "${#expected[@]}" ] || {
        cat "$log" >&2
        fail "$standard: expected ${#expected[@]} errors, got $count"
    }
    if grep -q 'unknown type name' "$log"; then
        cat "$log" >&2
        fail "$standard: a C++L word reached Clang as an unknown type name"
    fi
done

echo "C++L declarations erased from the program refuse a linkage specification by name"
