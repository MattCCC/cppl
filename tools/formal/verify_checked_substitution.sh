#!/usr/bin/env bash
# Native-only regression; not a formal proof and not a full kernel build.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cxx=${CXX:-clang++}
"$cxx" -std=c++23 -O1 -g -Wall -Wextra -Werror \
    -fsanitize=address,undefined -fno-sanitize-recover=all \
    -I"$root/kernel/include" \
    "$root/kernel/src/substitution.cpp" \
    "$root/tests/formal/checked_substitution_native.cpp" \
    -o "$work/substitution"
"$work/substitution"
printf '%s\n' 'Native checked-substitution regression passed (ASan/UBSan).'
