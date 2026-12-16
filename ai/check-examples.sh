#!/bin/sh
# A compiler-facing smoke test. Never count an ordinary syntax error as proof refusal.
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
compiler=${CPPL:-cppl}
if ! command -v "$compiler" >/dev/null 2>&1; then
    printf 'Compiler not found: %s\n' "$compiler" >&2
    exit 2
fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
passed=0
failed=0

report() {
    if [ "$1" = yes ]; then
        printf 'PASS %s\n' "$2"
        passed=$((passed + 1))
    else
        printf 'FAIL %s (exit %s)\n' "$2" "$rc" >&2
        cat "$log" >&2
        failed=$((failed + 1))
    fi
}

run() {
    rc=0
    "$compiler" "$1" -std=c++20 "$root/$2.cpp" > "$log" 2>&1 || rc=$?
}

# accepted <file>: proven, with nothing left trusted or unresolved. Matches the
# verdict of each obligation, not the trailing counts.
accepted() {
    run prove "$1"
    result=no
    if [ "$rc" -eq 0 ] && grep -Eq ': PROVEN ' "$log" && ! grep -Eq ': (TRUSTED|UNRESOLVED) ' "$log"; then
        result=yes
    fi
    report "$result" "$1"
}

# refused <file> <name>: an unresolved obligation names the declaration meant.
refused() {
    run prove "$1"
    result=no
    if [ "$rc" -ne 0 ] && [ "$rc" -lt 126 ] && grep -Eq ": UNRESOLVED [^']*'([^']* -> )?$2'" "$log"; then
        result=yes
    fi
    report "$result" "$1"
}

# ordinary <file>: C++ without C++L, which the compiler takes as it is.
ordinary() {
    run check "$1"
    result=no
    [ "$rc" -ne 0 ] || result=yes
    report "$result" "$1"
}

log="$tmp/log"
accepted examples/bounded-ok
refused examples/bounded-refused bounded
accepted examples/call-ok
refused examples/call-refused bump_zero
accepted examples/law-ok
refused examples/law-refused identity_returns_input
for name in withdraw division addition clamp; do
    ordinary "showcase/$name-plain"
    refused "showcase/$name-refused" "$name"
    accepted "showcase/$name-fixed"
done
printf 'Examples: %s passed, %s failed\n' "$passed" "$failed"
test "$failed" -eq 0
