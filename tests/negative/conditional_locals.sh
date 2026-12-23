#!/usr/bin/env bash
# SPEC: VERIFIED-019, VERIFIED-024, VERIFIED-027
# What a conditional local may not hide. A local the function never reads
# still owes the preconditions of the calls in its arms and the membership its
# type requires. A path is proven under its own conditions, and an order of
# reads that changes the value changes what is proven. The accepted twins are
# in `e2e/conditional_locals.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/conditional-locals-negative.XXXXXX")
fixture="$FIXTURES/conditional_locals.cpp"
log="$run/log"

if "$CPPL" -std=c++20 -c "$fixture" -o "$run/unit.o" --cppl-emit-evidence="$run/unit.ev" > "$log" 2>&1; then
    echo 'false claims about conditional locals were accepted' >&2
    exit 1
fi
if [ -e "$run/unit.o" ] || [ -e "$run/unit.ev" ]; then
    echo 'a refused unit left an object or evidence' >&2
    exit 1
fi

while IFS= read -r diagnostic; do
    if ! grep -qF -- "conditional_locals.cpp:$diagnostic" "$log"; then
        echo "not refused for the stated reason: $diagnostic" >&2
        cat "$log" >&2
        exit 1
    fi
done <<'DIAGNOSTICS'
14:27: error [proof-failure]: call-site precondition for 'unread_call -> positive' is not proven
15:12: error [proof-failure]: return path 'unread_call path 1' does not satisfy its contract
12:5: error [proof-failure]: verified function 'unread_call' does not satisfy its contract
24:31: error [kernel-rejection]: this value is not shown to satisfy refinement type 'Small'
36:12: error [proof-failure]: return path 'one_branch path 2' does not satisfy its contract
30:5: error [proof-failure]: verified function 'one_branch' does not satisfy its contract
45:12: error [proof-failure]: return path 'spread path 4' does not satisfy its contract
41:5: error [proof-failure]: verified function 'spread' does not satisfy its contract
54:12: error [proof-failure]: return path 'after_unread path 1' does not satisfy its contract
54:12: error [proof-failure]: return path 'after_unread path 3' does not satisfy its contract
50:5: error [proof-failure]: verified function 'after_unread' does not satisfy its contract
DIAGNOSTICS

# Nothing else is refused: the paths that hold are proven.
if [ "$(grep -c ': error \[' "$log")" -ne 11 ]; then
    echo 'the false claims were not refused by 11 errors' >&2
    cat "$log" >&2
    exit 1
fi
echo 'a conditional local hides no obligation, and each path is proven under its own conditions'
