#!/usr/bin/env bash
# This is a focused native regression, not a proof. Builder's access specifier
# is changed only in a disposable test translation unit.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
source_root=${CPPL_NATIVE_SOURCE_ROOT:-"$root"}
bash tools/formal/capture_native_sources.sh probe "$source_root" "$work/native_builder_probe.cpp"
cxx=${CXX:-g++}
"$cxx" -std=c++23 -O1 -g -Wall -Wextra -fsanitize=address,undefined -fno-sanitize-recover=all \
    -ffunction-sections -fdata-sections -I"$source_root/kernel/include" -I"$source_root/kernel/src" -I"$work" \
    tests/formal/native_builder_helpers.cpp "$source_root/kernel/src/types.cpp" "$source_root/kernel/src/linear.cpp" \
    -Wl,--gc-sections -o "$work/native_builder_helpers"
"$work/native_builder_helpers"
