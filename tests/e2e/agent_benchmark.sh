#!/usr/bin/env bash
# cppl-bench (ai/benchmark/README.md) with adapters that stand in for a model: one
# that is right passes every task, and one that is wrong, cheats or crashes passes
# none. Nothing runs without --allow-execution.
set -euo pipefail
export LC_ALL=C

CPPL="$1"
FIXTURES="$2"
WORK="$3"
BENCH="$CPPL_TOOL"
REPO="$FIXTURES/../.."
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/agent-benchmark.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    exit 1
}

bench() {
    "$BENCH" --adapter="$1" --model=stand-in --out="$2" --repo="$REPO" --cppl="$CPPL" "${@:3}"
}

cat > right << 'SCRIPT'
#!/bin/sh
request=$(cat)
case "$request" in
    '{"task":"clamp"'*) body='if (x > 10u) { return 10u; } return x;' ;;
    '{"task":"withdraw"'*) body='return balance - amount;' ;;
    '{"task":"increment"'*) body='return x + 1u;' ;;
    '{"task":"repair"'*) body='return x > 10u ? 10u : x;' ;;
esac
printf '{"body":"%s","tokens":7}' "$body"
SCRIPT
cat > wrong << 'SCRIPT'
#!/bin/sh
request=$(cat)
case "$request" in
    '{"task":"clamp"'*) echo '{"body":"return 10u;"}' ;;
    '{"task":"withdraw"'*) echo '{"body":"return balance; } int main() { return 0;"}' ;;
    '{"task":"increment"'*) echo 'return x + 1u;' ;;
    *) kill -SEGV $$ ;;
esac
SCRIPT
chmod +x right wrong

bench ./right passed --allow-execution > out || fail "the benchmark was not completed"
[ "$(grep -c '"passed": 4' out)" = 2 ] || fail "a right answer did not pass: $(cat out)"
[ "$(grep -c '"tokens": 7' out)" = 8 ] || fail "the tokens reported were lost"
cmp out passed/summary.json || fail "the summary written is not the one printed"
grep -q '"skills":null' passed/clamp-1-control/request.json || fail "the control was given the skills"
! grep -q '"skills":null' passed/clamp-1-skills/request.json || fail "the treatment was not given the skills"

bench ./wrong failed --allow-execution > out || fail "the benchmark was not completed"
[ "$(grep -c '"passed": 0' out)" = 2 ] || fail "a wrong answer passed: $(cat out)"

for arguments in "new" "passed --allow-execution" "new --allow-execution --trials=0"; do
    status=0
    # shellcheck disable=SC2086 # several arguments
    bench ./right $arguments > out 2> err || status=$?
    [ "$status" = 2 ] || fail "'$arguments' exited $status, not 2"
done
[ ! -e new ] || fail "a command that failed left its output directory"

echo "the benchmark passes right answers and no others"
