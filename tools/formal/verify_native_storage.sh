#!/usr/bin/env bash
# Exact source header and real STL operations, independent of Coq.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cxx=${CXX:-g++}
source "$root/tools/formal/native_source_lib.sh"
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
