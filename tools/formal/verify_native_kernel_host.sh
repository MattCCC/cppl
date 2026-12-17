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
for test in checked_substitution_native native_type_admission native_budget native_context_admission native_context_unwind native_fuel native_recursive_values native_linear_certificates native_builder_admission native_certificate_nested native_substitution_traversal native_term_rebuild native_comparator native_typing native_wide_division native_lookup native_box_boundary native_fact_scope native_acceptance_lifetime native_context_revision; do
    "$cxx" "${flags[@]}" "$root/tests/formal/$test.cpp" "${objects[@]}" -o "$work/$test"
    "$work/$test"
done
# Test-only STL oracle: reuse compiled production kernel objects, not a second core.
for mode in builder certificate; do
    source=linear
    if [[ $mode == certificate ]]; then source=certificate; fi
    bash tools/formal/prepare_native_ordered_reference.sh "$mode" "$root/kernel/src/$source.cpp" "$work/${source}_reference.cpp"
    "$cxx" "${flags[@]}" -I"$root/kernel/src" -c "$work/${source}_reference.cpp" -o "$work/${source}_reference.o"
done
"$cxx" "${flags[@]}" "$root/tests/formal/native_builder_ordered_differential.cpp" "${objects[@]}" \
    "$work/linear_reference.o" "$work/certificate_reference.o" -o "$work/native_builder_ordered_differential"
"$work/native_builder_ordered_differential"
# Reuse every actual kernel object except linear.cpp: the probe is that
# translation unit, with only the Builder access specifier changed.
bash tools/formal/capture_native_sources.sh probe "$root" "$work/native_builder_probe.cpp"
other_objects=()
for obj in "${objects[@]}"; do
    [[ $(basename "$obj") == linear.o ]] || other_objects+=("$obj")
done
[ "${#other_objects[@]}" = 13 ]
"$cxx" "${flags[@]}" -I"$work" -I"$root/kernel/src" \
    "$root/tests/formal/native_builder_recursive_guard.cpp" "${other_objects[@]}" -o "$work/native_builder_recursive_guard"
"$work/native_builder_recursive_guard"

"$work/native_typing" --capture > "$work/NativeTypingRowsInput.v"
[ "$(grep -c '^  ((' "$work/NativeTypingRowsInput.v")" = 23280 ]
if [ -n "$capture" ]; then cp "$work/NativeTypingRowsInput.v" "$(dirname "$capture")/NativeTypingRowsInput.v"; fi
"$cxx" "${flags[@]}" "$root/tools/formal/capture_native_fact_rows.cpp" "${objects[@]}" -o "$work/capture"
"$work/capture" > "$work/NativeFactRowsInput.v"
[ "$(grep -c '^  ((' "$work/NativeFactRowsInput.v")" = 2198 ]
if [ -n "$capture" ]; then cp "$work/NativeFactRowsInput.v" "$capture"; fi
printf '%s\n' 'Captured 2198 native fact configurations for Coq comparison (1300 integer, 898 float).'
printf '%s\n' 'Full native kernel host regression passed (14 translation units, ASan/UBSan); not a refinement proof.'
