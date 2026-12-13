#!/usr/bin/env bash
# Independent of Coq and the frontend. Builds ALL production kernel translation
# units, with the focused native regression programs. No proof claim.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"
if [ "$#" -gt 1 ]; then echo "usage: $0 [CAPTURE_OUTPUT.v]" >&2; exit 2; fi
capture=${1:-}
if [ -n "$capture" ]; then rm -f "$capture" "$(dirname "$capture")/NativeTypingRowsInput.v"; fi
bash tools/formal/check_native_inventory.sh "$root"
bash tests/formal/native_source_transport.sh "$root"
bash tests/formal/native_budget_guards.sh "$root"
bash tools/formal/verify_native_storage.sh
bash tools/formal/verify_native_builder.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cxx=${CXX:-g++}
flags=(-std=c++23 -O1 -g -Wall -Wextra -fsanitize=address,undefined -fno-sanitize-recover=all -I"$root/kernel/include")
objects=()
for source in "$root"/kernel/src/*.cpp; do
    obj="$work/$(basename "$source" .cpp).o"
    "$cxx" "${flags[@]}" -c "$source" -o "$obj"
    objects+=("$obj")
done
[ "${#objects[@]}" = 14 ]
for test in checked_substitution_native native_type_admission native_budget native_context_admission native_context_unwind native_fuel native_recursive_values native_linear_certificates native_certificate_nested native_substitution_traversal native_comparator native_typing native_wide_division native_lookup; do
    "$cxx" "${flags[@]}" "$root/tests/formal/$test.cpp" "${objects[@]}" -o "$work/$test"
    "$work/$test"
done
"$work/native_typing" --capture > "$work/NativeTypingRowsInput.v"
[ "$(grep -c '^  ((' "$work/NativeTypingRowsInput.v")" = 19360 ]
if [ -n "$capture" ]; then cp "$work/NativeTypingRowsInput.v" "$(dirname "$capture")/NativeTypingRowsInput.v"; fi
"$cxx" "${flags[@]}" "$root/tools/formal/capture_native_fact_rows.cpp" "${objects[@]}" -o "$work/capture"
"$work/capture" > "$work/NativeFactRowsInput.v"
[ "$(grep -c '^  ((' "$work/NativeFactRowsInput.v")" = 1266 ]
if [ -n "$capture" ]; then cp "$work/NativeFactRowsInput.v" "$capture"; fi
printf '%s\n' 'Captured 1266 native fact configurations for Coq comparison (384 integer, 882 float).'
printf '%s\n' 'Full native kernel host regression passed (14 translation units, ASan/UBSan); not a refinement proof.'
