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
for name in bounded call law; do
    case "$name" in
        bounded) claim=bounded;;
        call) claim=bump_zero;;
        law) claim=identity_returns_input;;
    esac
    for expected in ok refused; do
        log="$tmp/$name-$expected.log"
        rc=0
        "$compiler" prove -std=c++20 "$root/examples/$name-$expected.cpp" > "$log" 2>&1 || rc=$?
        # Match per-obligation verdict lines, not merely the trailing status counts.
        if [ "$expected" = ok ]; then
            if [ "$rc" -eq 0 ] && grep -Eq ': PROVEN ' "$log" && ! grep -Eq ': UNRESOLVED ' "$log"; then
                printf 'PASS %s-%s\n' "$name" "$expected"
                passed=$((passed + 1))
                continue
            fi
        else
            # The known declaration name must appear on the unresolved verdict line.
            if [ "$rc" -ne 0 ] && [ "$rc" -lt 126 ] && grep -E ': UNRESOLVED ' "$log" | grep -Fq "$claim"; then
                printf 'PASS %s-%s\n' "$name" "$expected"
                passed=$((passed + 1))
                continue
            fi
        fi
        printf 'FAIL %s-%s (exit %s)\n' "$name" "$expected" "$rc" >&2
        cat "$log" >&2
        failed=$((failed + 1))
    done
done
printf 'Examples: %s passed, %s failed\n' "$passed" "$failed"
test "$failed" -eq 0
