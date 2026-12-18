#!/usr/bin/env bash
# Optional local diagnostic. Requires jq and timeout (gtimeout on macOS).
set -euo pipefail
cd "$(dirname "$0")/.."
export HF_HUB_OFFLINE=1 TRANSFORMERS_OFFLINE=1
rtk --version
head=$(git rev-parse --short=12 HEAD)
status=$(code-review-graph status)
printf 'HEAD %s, %s\n' "$head" "$(grep 'Built at commit' <<<"$status")"
git status --porcelain | awk 'END {print NR, "changed paths. Check these directly."}'
code-review-graph search termination | jq -e '
  .search_mode == "hybrid" and (.results | length > 0)' >/dev/null
echo 'Offline hybrid search OK'
timer=timeout
command -v timeout >/dev/null || timer=gtimeout
requests='{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-03-26","capabilities":{},"clientInfo":{"name":"cppl","version":"1"}}}
{"jsonrpc":"2.0","method":"notifications/initialized"}
{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}'
printf '%s\n' "$requests" | "$timer" 20 code-review-graph serve |
    jq -es 'any(.[] | .result.tools[]?; .name == "query_graph_tool")' >/dev/null
echo 'MCP stdio query tool OK'
if [[ $status != *"Built at commit: $head"* ]]; then
    echo 'Index differs from HEAD. Run code-review-graph update.' >&2
    exit 1
fi
