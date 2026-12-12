#!/usr/bin/env bash
# The resource checker alone decides a memory safety claim (TRUST.md 15.1; RFC
# 0031 MSP-048, MSP-055), so it must be separate from every producer of the
# certificates it checks. Its sources, and the reviewed library models it
# compares asserted summaries with, include only the kernel's headers, their
# own and the standard library; the built libraries resolve no symbol of any
# other C++L component: never the front end, the Clang bridge, elaboration,
# obligations, automation or the formats that carry a certificate.
set -euo pipefail

ROOT="$1"
shift

# 1. Includes.
foreign=$(grep -rhoE '#include[[:space:]]+"[^"]+"' "$ROOT/resource" |
    grep -vE '"(cppl/kernel/[a-z_]+\.hpp|cppl/resource/[a-z_/]+\.hpp|check_support\.hpp)"' || true)
if [ -n "$foreign" ]; then
    echo "the resource checker includes headers outside the kernel and itself:" >&2
    echo "$foreign" >&2
    exit 1
fi

# 2. Symbols each library leaves for another to define.
for library in "$@"; do
    [ -f "$library" ] || {
        echo "no library at $library" >&2
        exit 1
    }
    undefined=$(nm -u -C "$library" 2>/dev/null | grep -E 'cppl::' | grep -vE 'cppl::(kernel|resource)::' || true)
    if [ -n "$undefined" ]; then
        echo "$library links against C++L components other than the kernel:" >&2
        echo "$undefined" | head -n 20 >&2
        exit 1
    fi
done

echo "the resource checker depends on nothing but the kernel and the standard library"
