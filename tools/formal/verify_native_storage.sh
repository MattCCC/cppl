#!/usr/bin/env bash
# Exact source header and real STL operations, independent of Coq.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cxx=${CXX:-g++}
source "$root/tools/formal/native_source_lib.sh"
"$cxx" -std=c++23 -O1 -g -Wall -Wextra -Werror \
    -I"$root/kernel/include" "$root/tests/formal/native_platform.cpp" -o "$work/native_platform"
"$work/native_platform"
native_pin "$root" kernel/include/cppl/kernel/box.hpp
native_pin "$root" kernel/include/cppl/kernel/types.hpp
native_pin "$root" kernel/include/cppl/kernel/term.hpp
native_pin "$root" kernel/include/cppl/kernel/proposition.hpp
native_pin "$root" kernel/include/cppl/kernel/proof.hpp
native_pin "$root" kernel/src/proposition.cpp
"$cxx" -std=c++23 -O1 -g -Wall -Wextra -Werror \
    -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer \
    -I"$root/kernel/include" "$root/tests/formal/native_storage.cpp" -o "$work/native_storage"
"$work/native_storage"
"$cxx" -std=c++23 -O1 -g -Wall -Wextra -Werror \
    -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer \
    -I"$root/kernel/include" "$root/tests/formal/native_box_empty.cpp" -o "$work/native_box_empty"
"$work/native_box_empty"
native_pin "$root" kernel/include/cppl/kernel/frame_buffer.hpp
"$cxx" -std=c++23 -O1 -g -Wall -Wextra -Werror \
    -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer \
    -I"$root/kernel/include" "$root/tests/formal/native_frame_buffer.cpp" -o "$work/native_frame_buffer"
"$work/native_frame_buffer"
native_pin "$root" kernel/include/cppl/kernel/ordered_table.hpp
"$cxx" -std=c++23 -O1 -g -Wall -Wextra -Werror \
    -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer \
    -I"$root/kernel/include" "$root/tests/formal/native_ordered_table.cpp" -o "$work/native_ordered_table"
"$work/native_ordered_table"
native_pin "$root" kernel/include/cppl/kernel/builder_fuel.hpp
"$cxx" -std=c++23 -O1 -g -Wall -Wextra -Werror \
    -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer \
    -I"$root/kernel/include" "$root/tests/formal/native_builder_fuel.cpp" -o "$work/native_builder_fuel"
"$work/native_builder_fuel"
# Exercise recursive owning fields and every allocation-failure prefix.
"$cxx" -std=c++23 -O1 -g -Wall -Wextra -Werror \
    -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer \
    -I"$root/kernel/include" "$root/tests/formal/native_recursive_unwind.cpp" -o "$work/native_recursive_unwind"
"$work/native_recursive_unwind"
# Isolated test of the exact native predicate. Its unrelated diagnostic
# describers are discarded; the full-kernel host gate links all modules.
"$cxx" -std=c++23 -O1 -g -Wall -Wextra -Werror \
    -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer \
    -ffunction-sections -fdata-sections -I"$root/kernel/include" \
    "$root/kernel/src/proposition.cpp" "$root/tests/formal/native_predicate_execution.cpp" \
    -Wl,--gc-sections -o "$work/native_predicate"
"$work/native_predicate"
printf '%s\n' 'Native Box, containers and predicate regression passed (ASan/UBSan); source semantics still require Coq checking.'
