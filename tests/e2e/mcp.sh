#!/usr/bin/env bash
# cppl-mcp (tools/cppl-mcp/README.md) over the real compiler: a kept contract is
# PROVEN and a broken one answers with an error, explained; the trust report is the
# compiler's; lint gives the compiler's records as findings, under the workspace's
# cppl-lint.json; formatting leaves the file alone; nothing is written in the
# workspace; and the server ends with its input.
set -euo pipefail
export LC_ALL=C

CPPL="$1"
FIXTURES="$2"
WORK="$3"
MCP="$CPPL_TOOL"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/mcp.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    exit 1
}

mkdir workspace
cat > workspace/kept.cpp << 'SOURCE'
verified unsigned bounded(unsigned x)
    ensures (result <= 10u)
{ if (x > 10u) { return 10u; } return x; }
SOURCE
cat > workspace/broken.cpp << 'SOURCE'
verified unsigned bounded(unsigned x)
    ensures (result <= 10u)
{ return x; }
SOURCE
cp "$FIXTURES/trust_closure.cpp" workspace/
# trust_closure.cpp has warnings, so the budget fails it; its one trusted Law
# nothing rests on is suppressed with a reason. The suppression for every file
# matches nothing in either source, and one source is not the project, so it is
# not reported as matching nothing: kept.cpp stays within the budget.
cat > workspace/cppl-lint.json << 'CONFIG'
{"format": "cppl-lint-config", "version": 1, "max_warnings": 0,
 "suppressions": [{"rule": "cppl.trust.unused", "path": "trust_closure.cpp", "subject": "never_used",
                   "reason": "kept unused on purpose"},
                  {"rule": "cppl.claim.runtime-checked", "reason": "checked at run time on purpose"}]}
CONFIG
cp -R workspace before

tool() {
    printf '{"jsonrpc":"2.0","id":%s,"method":"tools/call","params":{"name":"%s","arguments":%s}}\n' "$1" "$2" "$3"
}
{
    echo '{"jsonrpc":"2.0","id":0,"method":"initialize","params":{"protocolVersion":"2025-11-25","capabilities":{},"clientInfo":{"name":"test","version":"1"}}}'
    echo '{"jsonrpc":"2.0","method":"notifications/initialized"}'
    tool 1 cppl_version '{}'
    tool 2 cppl_check '{"path":"kept.cpp"}'
    tool 3 cppl_prove '{"path":"kept.cpp","standard":"c++23"}'
    tool 4 cppl_prove '{"path":"broken.cpp"}'
    tool 5 cppl_explain '{"path":"broken.cpp"}'
    tool 6 cppl_trust_report '{"path":"kept.cpp"}'
    tool 7 cppl_format '{"path":"kept.cpp"}'
    tool 8 cppl_capabilities '{}'
    tool 9 cppl_lint '{"path":"kept.cpp"}'
    tool 10 cppl_lint '{"path":"broken.cpp","standard":"c++23"}'
    tool 11 cppl_lint '{"path":"trust_closure.cpp"}'
} > requests
"$MCP" --workspace=workspace --docs="$FIXTURES/../../docs" --cppl="$CPPL" < requests > answers 2> err ||
    fail "the server failed: $(cat err)"
[ "$(wc -l < answers)" -eq 12 ] || fail "twelve requests got $(wc -l < answers) answers"

# answered <id> <isError> <text>
answered() {
    local answer
    answer=$(grep "^{\"jsonrpc\":\"2.0\",\"id\":$1," answers) || fail "request $1 has no answer"
    [[ "$answer" == *"\"isError\":$2"* ]] || fail "request $1 is not answered with isError $2: $answer"
    [[ "$answer" == *"$3"* ]] || fail "the answer to request $1 lacks '$3': $answer"
}
answered 1 false "CPPL compiler:"
answered 2 false 'status\":0'
answered 3 false "PROVEN function contract 'bounded'"
answered 4 true "UNRESOLVED function contract 'bounded'"
answered 5 true "counterexample"
answered 6 false "cppl-trust-report"
answered 7 false "    ensures (result <= 10u)"
answered 8 false "STATUS.md"
answered 9 false 'errors\":0,\"warnings\":0'
answered 9 false 'PROVEN\":1'
answered 9 false 'not_checked\":[\"cppl.law.unused\",\"cppl.proof.unused\",\"cppl.lint.suppression-unused\"]'
answered 10 true 'resolution\":\"counterexample'
answered 10 true 'exit_status\":1'
answered 11 true 'over_budget\":true'
answered 11 true 'reason\":\"kept unused on purpose'
answered 11 true 'suppressed\":1'
diff -r before workspace || fail "a tool changed the workspace"

status=0
"$MCP" < /dev/null > out 2> err || status=$?
[ "$status" = 2 ] || fail "a server without a workspace exited $status"
status=0
"$MCP" --workspace=no-such-directory < /dev/null > out 2> err || status=$?
[ "$status" = 2 ] || fail "a server over no directory exited $status"

echo "an agent reads the compiler's verdicts through cppl-mcp"
