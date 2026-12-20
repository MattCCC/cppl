#!/usr/bin/env bash
# `cppl-dev reproduce` and `cppl-dev minimize` (tools/cppl-dev/README.md) over the
# real compiler:
#
#   - a bundle holds the source as it was, the compiler's answer and no more, and
#     only its owner can enter it;
#   - a reduced source is shorter and the compiler refuses it for the same claim;
#   - an existing directory, a source with no such refusal, and one that needs a
#     file beside it are refused, and leave nothing behind.
set -euo pipefail
export LC_ALL=C

CPPL="$1"
WORK="$3"
DEV="$CPPL_TOOL"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/dev-reproduce.XXXXXX")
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

cat > broken.cpp << 'SOURCE'
// A comment the refusal does not need.
int ordinary(int value) {
    return value;
}

verified unsigned bounded(unsigned x)
    ensures (result <= 10u)
{
    return x;
}

int also_ordinary() {
    return 1;
}
SOURCE

exits 0 "$DEV" reproduce broken.cpp bundle --cppl="$CPPL"
cmp broken.cpp bundle/repro.cpp || fail "the bundle changed the source"
[ "$(cd bundle && echo *)" = "README.md diagnostics.json repro.cpp" ] || fail "the bundle holds other files"
grep -q "claim: *function contract 'bounded'" bundle/diagnostics.json || fail "the bundle lacks the verdict"
[ "$(find bundle -maxdepth 0 -perm 700)" = bundle ] || fail "others can enter the bundle"
exits 2 "$DEV" reproduce broken.cpp bundle --cppl="$CPPL"
exits 0 "$DEV" reproduce broken.cpp draft --cppl="$CPPL" --std=c++26
grep -q -- "-std=c++26" draft/README.md || fail "the instructions lost C++26"
exits 2 "$DEV" reproduce broken.cpp unknown --cppl="$CPPL" --std=c++29

exits 0 "$DEV" minimize broken.cpp reduced bounded --cppl="$CPPL" --std=c++23
[ "$(wc -l < reduced/repro.cpp)" -lt "$(wc -l < broken.cpp)" ] || fail "nothing was removed"
! grep -qE 'comment|int ordinary|return 1' reduced/repro.cpp || fail "lines the refusal does not need were kept"
status=0
"$CPPL" prove -std=c++23 reduced/repro.cpp > verdict 2>&1 || status=$?
[ "$status" = 1 ] || fail "the reduced source exits $status"
grep -q "UNRESOLVED function contract 'bounded'" verdict || fail "the reduced source is refused for another claim"
grep -q -- "-std=c++23" reduced/README.md || fail "the instructions name another standard"

exits 2 "$DEV" minimize broken.cpp none ordinary --cppl="$CPPL"
{ printf '#include "beside.hpp"\n' && cat broken.cpp; } > includes.cpp
touch beside.hpp
exits 2 "$DEV" minimize includes.cpp none bounded --cppl="$CPPL"
cp broken.cpp broken.txt
exits 2 "$DEV" reproduce broken.txt none --cppl="$CPPL"
exits 2 "$DEV" reproduce broken.cpp none --cppl="$CPPL" --std=c++03
[ ! -e none ] || fail "a command that failed left a directory"

echo "a refusal is bundled, and reduced to what it needs"
