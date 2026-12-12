#!/usr/bin/env bash
# The repository passing resource_boundary.sh shows only that today's includes
# pass. Trees built for it show what it must refuse: a header of another C++L
# component, whether by its path or by a bare name, and a private header taken
# from a directory other than the including file's own.
#
# Usage: resource_boundary_fixtures.sh <resource_boundary.sh> <work directory>
set -euo pipefail

CHECK="$1"
WORK="$2"

# A tree whose includes all pass: the kernel's and the checker's headers, and a
# private header beside each file that includes it.
tree() {
    local root="$WORK/$1"
    mkdir -p "$root/resource/src" "$root/resource/models/src" "$root/compiler/artifact/src"
    printf '#include "cppl/kernel/term.hpp"\n#include "cppl/resource/check.hpp"\n#include "check_support.hpp"\n' \
        > "$root/resource/src/check.cpp"
    printf '#pragma once\n#include "cppl/resource/models/summaries.hpp"\n' > "$root/resource/src/check_support.hpp"
    printf '#include "build.hpp"\n' > "$root/resource/models/src/view.cpp"
    printf '#pragma once\n' > "$root/resource/models/src/build.hpp"
    printf '#pragma once\n' > "$root/compiler/artifact/src/evidence_reader.hpp"
    echo "$root"
}

passes() {
    local root="$1"
    if ! bash "$CHECK" "$root" > "$WORK/out" 2>&1; then
        echo "resource_boundary.sh refused a tree it must accept:" >&2
        cat "$WORK/out" >&2
        exit 1
    fi
}

# The tree with `line` added to resource/src/check.cpp is refused, naming it.
refuses() {
    local name="$1" line="$2"
    local root
    root=$(tree "$name")
    printf '%s\n' "$line" >> "$root/resource/src/check.cpp"
    if bash "$CHECK" "$root" > "$WORK/out" 2>&1; then
        echo "resource_boundary.sh accepted $line ($name)" >&2
        exit 1
    fi
    if ! grep -qF "$line" "$WORK/out"; then
        echo "resource_boundary.sh refused $name without naming $line:" >&2
        cat "$WORK/out" >&2
        exit 1
    fi
}

passes "$(tree accepted)"

refuses component '#include "cppl/artifact/evidence.hpp"'
refuses kernel-source '#include "cppl/kernel/../artifact/evidence.hpp"'
# Another component's private header, by its bare name.
refuses bare-foreign '#include "evidence_reader.hpp"'
# The models' private header is theirs, not the checker's.
refuses bare-sibling '#include "build.hpp"'
refuses path '#include "../models/src/build.hpp"'
refuses out-of-tree '#include "../../compiler/artifact/src/evidence_reader.hpp"'

# A link beside the file to a header out of the tree is no header of its own.
root=$(tree linked)
ln -s ../../compiler/artifact/src/evidence_reader.hpp "$root/resource/src/linked.hpp"
printf '#include "linked.hpp"\n' >> "$root/resource/src/check.cpp"
if bash "$CHECK" "$root" > "$WORK/out" 2>&1; then
    echo "resource_boundary.sh accepted a linked header" >&2
    exit 1
fi

echo "resource_boundary.sh refuses every foreign include it was shown"
