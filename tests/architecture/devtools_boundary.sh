#!/usr/bin/env bash
# The developer tools are clients of the compiler (docs/ARCHITECTURE.md): they
# run it and read what it writes, so none of them links a component of it. One
# that did could answer a question only the compiler's kernel may.
set -euo pipefail

for tool in "$@"; do
    symbols=$(nm -C --defined-only "$tool")
    if ! grep -q 'cppl::devtools::' <<< "$symbols"; then
        echo "'$tool' does not link the developer tools' library" >&2
        exit 1
    fi
    others=$(grep -oE 'cppl::[a-z_]+::[A-Za-z_]+' <<< "$symbols" | sort -u |
        grep -vE '^cppl::(devtools|json)::|^cppl::source::(Digest|Hasher|hash_bytes)$' || true)
    if [ -n "$others" ]; then
        echo "'$tool' links components of the compiler:" >&2
        echo "$others" | head -n 20 >&2
        exit 1
    fi
done

echo "the developer tools link no component of the compiler"
