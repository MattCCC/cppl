#!/usr/bin/env bash
# Compare payload sizes locally. No prompts, telemetry or network access.
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C
baseline=${1:-c2e0b9de41d5996ef8fb8e3a0feb8bae5d6a6871}
original=$(git cat-file -s "$baseline:AGENTS.md")
startup=$(wc -c <AGENTS.md)
printf '%-20s %10s %10s %9s %12s\n' sample before_B after_B saved est_tokens_BA
row() {
    awk -v label="$1" -v before="$2" -v after="$3" 'BEGIN {
        printf "%-20s %10d %10d %8.1f%% %6d/%-6d\n", label, before, after,
          100*(before-after)/before, int((before+3)/4), int((after+3)/4)
    }'
}
row startup-file "$original" "$startup"
if ((original > 32768)); then original=32768; fi
row startup-32KiB "$original" "$startup"
sample() {
    local after
    after=$(bash scripts/cppl-context "$1" termination | wc -c)
    row "$1" "$(wc -c <"$2")" "$after"
}
sample implementation docs/agent/IMPLEMENTATION_MAP.md
sample tests docs/agent/TEST_MATRIX.md
sample status docs/STATUS.md
sample trust docs/TRUST.md
row feature-rules "$(wc -c <docs/SPEC.md)" "$(bash scripts/cppl-context feature termination --rules | wc -c)"
if command -v code-review-graph >/dev/null; then
    raw=$(for q in callers_of callees_of tests_for; do code-review-graph query "$q" main; done | wc -c)
    compact=$(bash scripts/cppl-context symbol main | wc -c)
    row symbol-main "$raw" "$compact"
else
    echo 'Skipping optional graph benchmark'
fi
echo 'Token estimates use 4 bytes/token. See docs/agent/LOCAL_TOOLS.md.'
