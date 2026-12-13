#!/usr/bin/env bash
# Native regression for the pinned production types.cpp; not a formal proof.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cxx=${CXX:-clang++}
"$cxx" -std=c++23 -O1 -g -Wall -Wextra -Werror \
    -fsanitize=address,undefined -fno-sanitize-recover=all \
    -I"$root/kernel/include" "$root/kernel/src/types.cpp" \
    "$root/tests/formal/native_type_admission.cpp" -o "$work/type-admission"
"$work/type-admission"
printf '%s\n' 'Native recursive type admission regression passed (ASan/UBSan).'
