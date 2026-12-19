#!/usr/bin/env bash
# Dependency direction is an architectural invariant, not a convention.
#
# The kernel is the final authority on proof validity, so it must not depend on
# the frontend, the Clang bridge, the VIR, solvers, diagnostics rendering or
# editor tooling (ARCHITECTURE.md 56, 95; TRUST.md 5.4).
set -euo pipefail

KERNEL_SOURCE="${1%/}"
shift
[[ -d "$KERNEL_SOURCE/src" && $# -gt 0 ]] || exit 1

# 1. A private header must actually be beside its includer. The derived
# producer sees the public kernel headers. The checker cannot see the
# producer's headers, even though both public paths start with cppl/kernel/.
links=$(find "$KERNEL_SOURCE" -type l -print)
if [[ -n "$links" ]]; then
    printf 'unexpected link in kernel sources:\n%s\n' "$links" >&2
    exit 1
fi
while IFS= read -r -d '' file; do
    directory=${file%/*}
    includes=$(grep -oE '#[[:blank:]]*include[[:blank:]]*("[^"]+"|<[^>]+>)' "$file" || [[ $? == 1 ]])
    while IFS= read -r directive; do
        [[ -n "$directive" ]] || continue
        if [[ "$directive" == *'<'* && "$directive" != *'"'* ]]; then
            # Standard library names have no path component.
            [[ "$directive" != */* ]] && continue
            header=${directive#*<}
            header=${header%>}
        else
            header=${directive#*\"}
            header=${header%\"}
            if [[ "$header" =~ ^[a-z_]+\.hpp$ && -f "$directory/$header" &&
                  ( "$directory" == "$KERNEL_SOURCE/src" || "$directory" == "$KERNEL_SOURCE/derived" ) ]]; then
                continue
            fi
        fi
        if [[ "$header" =~ ^cppl/kernel/[a-z_]+\.hpp$ ]]; then
            [[ -f "$KERNEL_SOURCE/include/$header" ]] && continue
            [[ "$file" == "$KERNEL_SOURCE"/derived/* && -f "$KERNEL_SOURCE/derived/include/$header" ]] && continue
        fi
        printf 'foreign kernel include in %s: %s\n' "${file#"$KERNEL_SOURCE"/}" "$directive" >&2
        exit 1
    done <<< "$includes"
done < <(find "$KERNEL_SOURCE" -type f -print0)

# 2. Inspect every requested archive. An absent archive or failed nm
# invocation must never count as a successful dependency check.
for library in "$@"; do
    if [[ ! -f "$library" ]]; then
        echo "no library at $library" >&2
        exit 1
    fi
    symbols=$(nm -u -C "$library")
    undefined=$(awk '{ original = $0; gsub(/cppl::kernel::/, "") } /cppl::/ { print original }' <<< "$symbols")
    if [ -n "$undefined" ]; then
        echo "$library links against other C++L components:" >&2
        echo "$undefined" >&2
        exit 1
    fi
done

echo "the kernel depends on nothing but itself and the standard library"
