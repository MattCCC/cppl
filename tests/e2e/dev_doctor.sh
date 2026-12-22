#!/usr/bin/env bash
# `cppl-dev doctor` (tools/cppl-dev/README.md) finds the real compiler healthy in
# every language mode, and finds one that proves everything, and one that refuses
# everything, unhealthy. What is not a CPPL compiler is an error.
set -euo pipefail

CPPL="$1"
WORK="$3"
DEV="$CPPL_TOOL"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/dev-doctor.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    exit 1
}

exits() {
    local expected="$1" status=0
    shift
    "$@" > out 2> err || status=$?
    [ "$status" = "$expected" ] || fail "'$*' exited $status, not $expected: $(cat out err)"
}

exits 0 "$DEV" doctor --cppl="$CPPL"
[ "$(grep -c '"standard": ' out)" = 2 ] || fail "doctor did not make its two probes"
[ "$(grep -c '"available": true' out)" = 3 ] || fail "doctor did not find the tools beside the compiler"
exits 0 "$DEV" doctor --matrix --cppl="$CPPL"
[ "$(grep -c '"ok": true' out)" = 9 ] || fail "doctor did not probe every language mode"
for standard in c++17 c++20 c++23 c++26; do
    [ "$(grep -Fc "\"standard\": \"$standard\"" out)" = 2 ] || fail "missing probes for $standard"
done

# A compiler that says the same of every program.
impostor() {
    cat > "$1" << SCRIPT
#!/bin/sh
[ "\$1" = --cppl-version ] && { echo "CPPL compiler: 0"; exit 0; }
echo "x.cpp:1:1: $2 function contract 'bounded' [obligation 1]: reason"
exit $3
SCRIPT
    chmod +x "$1"
}
impostor credulous PROVEN 0
impostor refusing UNRESOLVED 1
exits 1 "$DEV" doctor --cppl=./credulous
exits 1 "$DEV" doctor --cppl=./refusing

exits 2 "$DEV" doctor --cppl=/bin/true
exits 2 "$DEV" doctor --cppl=./no-such-compiler
exits 2 "$DEV" summary --matrix report.json

echo "doctor tells a working compiler from one that is not"
