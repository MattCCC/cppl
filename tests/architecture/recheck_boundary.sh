#!/usr/bin/env bash
# The rechecker trusts the kernel and nothing else of the compiler (TRUST.md
# "Independent rechecking"). What it includes and what it links are the kernel
# and the evidence format: never the front end, the Clang bridge, elaboration,
# obligations or automation that produced the evidence it checks.
set -euo pipefail

ROOT="$1"
RECHECK="$2"

# 1. Its sources, and the evidence format's, include only the kernel's headers,
#    the format's own and the standard library.
sources=("$ROOT"/tools/cppl-recheck/*.cpp
    "$ROOT"/compiler/artifact/include/cppl/artifact/evidence.hpp
    "$ROOT"/compiler/artifact/src/evidence_*.cpp
    "$ROOT"/compiler/artifact/src/evidence_*.hpp)
foreign=$(grep -hoE '#include[[:space:]]+"[^"]+"' "${sources[@]}" |
    grep -vE '"(cppl/kernel/[a-z_]+\.hpp|cppl/artifact/evidence\.hpp|evidence_names\.hpp|evidence_reader\.hpp)"' || true)
if [ -n "$foreign" ]; then
    echo "the rechecker includes headers outside the kernel and the evidence format:" >&2
    echo "$foreign" >&2
    exit 1
fi

# 2. The built tool defines the kernel's check and no symbol of any other C++L
#    component.
symbols=$(nm -C --defined-only "$RECHECK")
if ! grep -q 'cppl::kernel::check(' <<< "$symbols"; then
    echo "the rechecker does not link the kernel's check" >&2
    exit 1
fi
others=$(grep -E 'cppl::' <<< "$symbols" | grep -vE 'cppl::(kernel|artifact)::' || true)
if [ -n "$others" ]; then
    echo "the rechecker links C++L components other than the kernel and the evidence format:" >&2
    echo "$others" | head -n 20 >&2
    exit 1
fi

echo "the rechecker depends on nothing but the kernel, the evidence format and the standard library"
