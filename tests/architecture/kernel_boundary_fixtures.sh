#!/usr/bin/env bash
# The checker must stay independent of the derived producer even when
# their private headers have the same basenames as other components.
set -euo pipefail

check="$1"
work="$2"
library="$3"
root="$work/kernel"
mkdir -p "$root/src" "$root/derived/include/cppl/kernel" "$root/include/cppl/kernel"
printf '#pragma once\n' > "$root/include/cppl/kernel/term.hpp"
printf '#include "cppl/kernel/term.hpp"\n' > "$root/derived/include/cppl/kernel/derived.hpp"
printf '#include "cppl/kernel/term.hpp"\n' > "$root/src/local.hpp"
printf '#include "cppl/kernel/derived.hpp"\n' > "$root/derived/structure.hpp"
printf '#include "local.hpp"\n' > "$root/src/check.cpp"
printf '#include "structure.hpp"\n#include <vector>\n' > "$root/derived/family.cpp"
bash "$check" "$root" "$library"

reject_include() {
    local file="$root/$1" line="$2"
    printf '%s\n' "$line" > "$file"
    if bash "$check" "$root" "$library" > "$work/log" 2>&1 || ! grep -Fq "$line" "$work/log"; then
        printf 'missing refusal of %s in %s\n' "$line" "$file" >&2
        cat "$work/log" >&2
        exit 1
    fi
    printf '\n' > "$file"
}

reject_include src/cross.cpp '#include "cppl/kernel/derived.hpp"'
reject_include src/cross.cpp '#include "structure.hpp"'
reject_include derived/cross.cpp '#include "local.hpp"'
reject_include derived/cross.cpp '#include "../src/local.hpp"'
reject_include src/cross.cpp '#include "cppl/kernel/../frontend/lexer.hpp"'
reject_include src/cross.cpp '# include "cppl/diagnostics/diagnostic.hpp"'
reject_include derived/cross.cpp '#include <clang-c/Index.h>'
reject_include derived/cross.cpp '#include <cppl/frontend/lexer.hpp>'
reject_include src/cross.cpp '#include "cppl/kernel/missing.hpp"'
if bash "$check" "$root" "$library" "$work/missing.a" > "$work/log" 2>&1; then
    echo "an unchecked archive passed" >&2
    exit 1
fi

printf '#pragma once\n' > "$work/external.hpp"
ln -s "$work/external.hpp" "$root/derived/linked.hpp"
printf '#include "linked.hpp"\n' > "$root/derived/cross.cpp"
if bash "$check" "$root" "$library" > "$work/log" 2>&1 || ! grep -Fq "linked.hpp" "$work/log"; then
    echo "a linked private header passed" >&2
    exit 1
fi
echo "kernel include and archive boundary fixtures passed"
