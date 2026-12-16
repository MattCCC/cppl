#!/usr/bin/env bash
# cppl-dev over trust reports the real compiler writes (tools/cppl-dev/README.md):
#
#   - a report is summarized with the counts it holds, and a report under a
#     memory safety profile keeps its claim;
#   - a report equals itself and the report of the same compile made again, and
#     a claim that is gone makes the comparison ask for a review, exit 1;
#   - the reports of several units are kept in a snapshot, which is never
#     overwritten, and compared unit by unit;
#   - a file that is not a report, and a wrong command line, exit 2.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
DEV="$CPPL_TOOL"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/dev-reports.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    exit 1
}

# exits <status> <command...>: its output is left in `out` and `err`.
exits() {
    local expected="$1" status=0
    shift
    "$@" > out 2> err || status=$?
    [ "$status" = "$expected" ] || fail "'$*' exited $status, not $expected: $(cat err)"
}

cat > one.cpp << 'SOURCE'
verified int kept(int value)
    expects (value >= 0)
    ensures (result == value)
{
    return value;
}
SOURCE
cp one.cpp two.cpp
cat >> two.cpp << 'SOURCE'
verified bool same(int left, int right)
    ensures (result == (left == right))
{
    return left == right;
}
SOURCE
report() {
    "$CPPL" -std=c++20 -c "$1" -o unit.o --cppl-emit-trust-report="$2" "${@:3}" || fail "'$1' was not compiled"
}
cp two.cpp unit.cpp
report unit.cpp before.json
report unit.cpp again.json
cp one.cpp unit.cpp
report unit.cpp after.json
report unit.cpp memory.json --cppl-profile=memory-safe
report "$FIXTURES/trust_closure.cpp" trusted.json

exits 0 "$DEV" summary trusted.json
for key in laws_proven laws_trusted trust_dependent_claims; do
    count=$(sed -n "s/^    \"$key\": \([0-9]*\),\$/\1/p" trusted.json)
    grep -q "\"$key\": $count," out || fail "the summary does not give the report's '$key'"
done
grep -q '"memory_safety": null' out || fail "a report without a profile has a memory safety claim"
exits 0 "$DEV" summary memory.json
grep -q '"claim": ' out || fail "the summary lost the memory safety claim"

exits 0 "$DEV" diff before.json before.json
exits 0 "$DEV" diff before.json again.json
grep -q '"review_required": false' out || fail "the same compile needs a review"
exits 1 "$DEV" diff before.json after.json
grep -q '"review_required": true' out || fail "a claim that is gone needs no review"
grep -q '"subject": "same"' out || fail "the comparison does not name the claim that is gone"
exits 1 "$DEV" diff after.json memory.json

exits 0 "$DEV" badge after.json
grep -q '^<svg .*</svg>$' out || fail "the badge is not one SVG element"

printf '[{"id": "unit", "path": "before.json"}, {"id": "trusted", "path": "trusted.json"}]' > manifest.json
exits 0 "$DEV" snapshot manifest.json before.snapshot
exits 2 "$DEV" snapshot manifest.json before.snapshot
printf '[{"id": "unit", "path": "after.json"}, {"id": "trusted", "path": "trusted.json"}]' > manifest.json
exits 0 "$DEV" snapshot manifest.json after.snapshot
exits 0 "$DEV" snapshot-summary after.snapshot
[ "$(grep -c '"id": ' out)" = 2 ] || fail "the summary does not list both units"
exits 0 "$DEV" snapshot-diff before.snapshot before.snapshot
exits 1 "$DEV" snapshot-diff before.snapshot after.snapshot
grep -q '"subject": "same"' out || fail "the comparison does not name the claim that is gone"
exits 2 "$DEV" snapshot-summary after.json

exits 2 "$DEV" summary one.cpp
exits 2 "$DEV" summary no-such-file.json
exits 2 "$DEV" summary .
exits 2 "$DEV"
exits 2 "$DEV" diff before.json
exits 2 "$DEV" no-such-command
exits 2 "$DEV" summary --no-such-option
grep -qxF "Try 'cppl-dev --help'." err || fail "a wrong command line does not point to the help"

echo "cppl-dev reads, compares and draws the compiler's trust reports"
