#!/usr/bin/env bash
# cppl-dev lint over what the real compiler records (tools/cppl-dev/README.md,
# "Linting"):
#
#   - a unit whose claims are proven outright has no finding and exits 0;
#   - a refused Law is an error, with its obligation and the counterexample the
#     compiler found, and exits 1;
#   - the trust report's records give their findings: the one contract holding
#     vacuously, the one trusted Law nothing rests on, claims resting on
#     trusted Laws and on unsafe code;
#   - a suppression needs a reason, hides only what it names, and a refusal
#     cannot be suppressed; a stale one is reported;
#   - the warning budget fails a run past it;
#   - the output is the same whatever order the sources are named in, and SARIF
#     names its version and every rule;
#   - a compiler that writes no results, or whose exit status and results
#     disagree, a wrong command line, configuration or source never pass.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
DEV="$CPPL_TOOL"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/dev-lint.XXXXXX")
cd "$run"
mkdir src

fail() {
    echo "$1" >&2
    exit 1
}

# exits <status> <command...>: its output is left in `out` and `err`.
exits() {
    local expected="$1" status=0
    shift
    "$@" > out 2> err || status=$?
    [ "$status" = "$expected" ] || fail "'$*' exited $status, not $expected: $(cat err) $(head -c 2000 out)"
}

# count <pattern>: how many lines of `out` match it.
count() {
    grep -c -- "$1" out || true
}

lint() {
    "$DEV" lint "--cppl=$CPPL" "$@"
}

cat > src/kept.cpp << 'SOURCE'
verified int kept(int value)
    expects (value >= 0)
    ensures (result == value)
{
    return value;
}
SOURCE
cat > src/refused.cpp << 'SOURCE'
pure unsigned identity(unsigned x) {
    return x;
}

law identity_returns_input(unsigned x)
    proves (identity(x) == 0u);
SOURCE
cp "$FIXTURES/exceptions.cpp" "$FIXTURES/trust_closure.cpp" "$FIXTURES/unsafe_boundary.cpp" src/

# A unit proven outright, with no claim that rests on anything.
exits 0 lint src/kept.cpp
grep -qx '0 error(s), 0 warning(s), 0 note(s), 0 suppressed' out || fail "a proven unit has findings: $(cat out)"
grep -qx 'claims: PROVEN 1; proven relative to trusted Laws: 0' out || fail "the claims are not counted: $(cat out)"

# A refused Law: an error naming its obligation, with the compiler's
# counterexample, and the counterexample stated once.
exits 1 lint --format=json src/refused.cpp
[ "$(count '"rule": "cppl.compiler.kernel-rejection"')" = 1 ] || fail "the refused Law is not one error"
grep -q '"resolution": "counterexample"' out || fail "the counterexample the compiler found is lost"
grep -q '"status": "UNRESOLVED"' out || fail "the refused obligation lost its status"
grep -q '"value": "1"' out || fail "the counterexample's value is lost"
grep -q '"exit_status": 1' out || fail "the document does not give the exit status"
exits 1 lint src/refused.cpp
[ "$(count 'counterexample')" = 1 ] || fail "the counterexample is stated more than once: $(cat out)"

# The one contract holding vacuously in exceptions.cpp is never_returns.
exits 0 lint --format=json src/exceptions.cpp
[ "$(count '"rule": "cppl.contract.vacuous"')" = 1 ] || fail "not exactly one contract holds vacuously"
grep -q '"subject": "never_returns"' out || fail "the vacuous contract is not never_returns"

# trust_closure.cpp: never_used is the one trusted Law nothing rests on; five
# Laws are trusted; claims rest on them.
exits 0 lint --format=json src/trust_closure.cpp
[ "$(count '"rule": "cppl.trust.unused"')" = 1 ] || fail "not exactly one trusted Law is unused"
grep -q '"subject": "never_used"' out || fail "the unused trusted Law is not never_used"
[ "$(count '"rule": "cppl.claim.trusted"')" = 5 ] || fail "the trusted Laws are not five"
[ "$(count '"rule": "cppl.claim.rests-on-trusted"')" -gt 0 ] || fail "no claim rests on a trusted Law"
exits 0 lint --format=json src/unsafe_boundary.cpp
[ "$(count '"rule": "cppl.claim.rests-on-unsafe"')" -gt 0 ] || fail "no claim depends on unsafe code"
[ "$(count '"rule": "cppl.compiler.partial-correctness"')" -gt 0 ] || fail "the compiler's warnings are lost"

# A comment with a reason suppresses the vacuous contract on the next line,
# and the finding keeps its reason.
awk '/^verified int never_returns/ { print "// cppl-lint: allow cppl.contract.vacuous -- throws on every path by design" } { print }' \
    src/exceptions.cpp > src/suppressed.cpp
exits 0 lint --format=json src/suppressed.cpp
grep -q '"reason": "throws on every path by design"' out || fail "the suppression lost its reason"
grep -q '"suppressed": 1' out || fail "the suppressed finding is not counted"
grep -q '"warnings": 0' out || fail "a suppressed finding still counts as a warning"

# A comment without a reason, and one naming a refusal, are errors; the
# refusal stays.
{
    echo '// cppl-lint: allow cppl.contract.vacuous'
    echo '// cppl-lint: allow cppl.compiler.kernel-rejection -- trust me'
    cat src/refused.cpp
} > src/unsuppressable.cpp
exits 1 lint --format=json src/unsuppressable.cpp
[ "$(count '"rule": "cppl.lint.suppression-invalid"')" = 2 ] || fail "invalid suppressions are not errors"
[ "$(count '"rule": "cppl.compiler.kernel-rejection"')" = 1 ] || fail "a refusal was suppressed"

# A stale comment is reported.
{
    echo '// cppl-lint: allow cppl.contract.vacuous -- nothing here holds vacuously'
    cat src/kept.cpp
} > src/stale.cpp
exits 0 lint --format=json src/stale.cpp
[ "$(count '"rule": "cppl.lint.suppression-unused"')" = 1 ] || fail "a stale suppression is not reported"

# The configuration: levels, budget and suppressions.
cat > strict.json << 'CONFIG'
{"format": "cppl-lint-config", "version": 1, "rules": {"cppl.contract.vacuous": "error"}}
CONFIG
exits 1 lint --config=strict.json src/exceptions.cpp
cat > budget.json << 'CONFIG'
{"format": "cppl-lint-config", "version": 1, "max_warnings": 0}
CONFIG
exits 1 lint --config=budget.json src/exceptions.cpp
grep -q 'warnings exceed the budget of 0' out || fail "the budget is not reported"
exits 0 lint --max-warnings=1 src/exceptions.cpp
exits 1 lint --max-warnings=0 src/exceptions.cpp
cat > cppl-lint.json << 'CONFIG'
{"format": "cppl-lint-config", "version": 1, "max_warnings": 0,
 "suppressions": [{"rule": "cppl.contract.vacuous", "path": "src/exceptions.cpp", "subject": "never_returns",
                   "reason": "throws on every path by design"}]}
CONFIG
exits 0 lint src/exceptions.cpp
rm cppl-lint.json
printf '{"format": "cppl-lint-config", "version": 1, "suppressions": [{"rule": "cppl.contract.vacuous"}]}' > noreason.json
exits 2 lint --config=noreason.json src/kept.cpp
grep -q 'has no reason' err || fail "a suppression without a reason is not refused by name"
printf '{"format": "cppl-lint-config", "version": 1, "rules": {"cppl.compiler.kernel-rejection": "off"}}' > lower.json
exits 2 lint --config=lower.json src/kept.cpp
printf '{"format": "cppl-lint-config", "version": 1, "rules": {"cppl.no-such-rule": "off"}}' > unknown.json
exits 2 lint --config=unknown.json src/kept.cpp

# The same output, byte for byte, whatever order the sources are named in.
exits 1 lint --format=json src/refused.cpp src/exceptions.cpp src/trust_closure.cpp
mv out forward.json
exits 1 lint --format=json src/trust_closure.cpp src/exceptions.cpp src/refused.cpp
cmp -s forward.json out || fail "the order of the sources changes the output"

exits 1 lint --format=sarif src/refused.cpp src/exceptions.cpp
grep -q '"version": "2.1.0"' out || fail "SARIF does not name its version"
grep -q '"ruleId": "cppl.compiler.kernel-rejection"' out || fail "SARIF lost the refusal"
grep -q '"uriBaseId": "PROJECTROOT"' out || fail "SARIF does not place results under the project"
[ "$(count '"defaultConfiguration"')" = "$(count '"shortDescription"')" ] || fail "a SARIF rule is incomplete"

# A compiler that writes no results never passes.
exits 1 "$DEV" lint --cppl=/bin/false --format=json src/kept.cpp
grep -q '"rule": "cppl.results.missing"' out || fail "missing results are not an error"
grep -q '"complete": false' out || fail "a run without results is called complete"

# The exit status and the document must tell the same story, or the unit has
# no results: each compiler below runs the real one and changes only the
# status of one command.
stand_in() {
    local name="$1" command="$2" status="$3"
    printf '#!/bin/sh\nif [ "$1" = %s ]; then "%s" "$@"; exit %s; fi\nexec "%s" "$@"\n' \
        "$command" "$CPPL" "$status" "$CPPL" > "$name"
    chmod +x "$name"
}
stand_in fails-late check 1
stand_in passes-anyway check 0
stand_in exits-two check 2
stand_in refuses-report trust-report 1
# A unit that verifies, from a compiler that then fails.
exits 1 "$DEV" lint --cppl="$PWD/fails-late" --format=json src/kept.cpp
grep -q 'exited 1, and its document reports no error' out || fail "a failure after the document is not reported"
grep -q '"complete": false' out || fail "a run whose compiler failed is called complete"
# A refusal from a compiler that says it succeeded: not read, even for its error.
exits 1 "$DEV" lint --cppl="$PWD/passes-anyway" --format=json src/refused.cpp
grep -q 'exited 0, and its document reports an error' out || fail "a success over a refusal is believed"
[ "$(count '"rule": "cppl.compiler.kernel-rejection"')" = 0 ] || fail "a document contradicting its status was read"
# A status `check` never gives, even with a document that explains a refusal.
exits 1 "$DEV" lint --cppl="$PWD/exits-two" --format=json src/refused.cpp
grep -q 'exited 2' out || fail "an unknown exit status is not reported"
[ "$(count '"rule": "cppl.results.missing"')" = 1 ] || fail "an unknown exit status gives no missing results"
[ "$(count '"rule": "cppl.compiler.kernel-rejection"')" = 0 ] || fail "a document with an unknown exit status was read"
# A trust report refused for a unit that verified.
exits 1 "$DEV" lint --cppl="$PWD/refuses-report" --format=json src/trust_closure.cpp
grep -q 'no trust report for this unit: .*trust-report.* exited 1' out || fail "a refused trust report is not reported"
[ "$(count '"rule": "cppl.trust.unused"')" = 0 ] || fail "trust findings came without a trust report"

# A wrong command line, format or source.
exits 2 "$DEV" lint
exits 2 lint --format=xml src/kept.cpp
exits 2 lint src/no-such-file.cpp
exits 2 lint --max-warnings=-1 src/kept.cpp
exits 2 lint --timeout=0 src/kept.cpp
exits 2 "$DEV" summary --format=json src/kept.cpp
grep -qxF "Try 'cppl-dev --help'." err || fail "a wrong command line does not point to the help"

echo "cppl-dev lint reports what the compiler records, levelled, suppressed only with a reason, and stable"
