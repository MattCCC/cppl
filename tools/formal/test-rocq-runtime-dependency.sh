#!/bin/sh
# Regression tests for the Rocq 9.3 dependency-graph boundary.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
cd "$tmp"
printf '%s\n' Audit Syntax > modules
worker="$tmp/lib/rocq-runtime/rocqworker"
mkdir -p "$(dirname "$worker")" "$tmp/lib/coq"
printf '%s\n' '#!/bin/sh' 'exit 0' > "$worker"
chmod +x "$worker"
raw="$tmp/lib/coq/../rocq-runtime/rocqworker"
run_graph() {
    CPPL_ROCQ_GRAPH_WORKER="$worker" CPPL_ROCQ_GRAPH_WORKER_RAW="$raw" \
        awk -f "$here/rocq-build-graph.awk" modules deps > graph.mk 2> graph.err
}
reject() {
    printf '%s\n' "$1" 'Syntax.vo Syntax.glob: Syntax.v' > deps
    if run_graph; then
        echo "unexpected dependency acceptance: $1" >&2
        exit 1
    fi
    grep -F "$2" graph.err >/dev/null
}
for path in "$worker" "$raw"; do
    printf '%s\n' "Audit.vo Audit.glob Audit.v.beautified Audit.required_vo: Audit.v $path Syntax.vo" \
        "Syntax.vo Syntax.glob: Syntax.v $path" > deps
    run_graph
    grep -Fx 'module_Audit: module_Syntax' graph.mk >/dev/null
    grep -Fx 'module_Syntax:' graph.mk >/dev/null
    if grep -F rocqworker graph.mk >/dev/null; then
        echo 'runtime worker leaked into the local Make DAG' >&2; exit 1
    fi
done
reject 'Audit.vo Audit.glob: Audit.v /untrusted/rocq-runtime/rocqworker Syntax.vo' 'unsupported dependency'
reject 'Audit.vo Audit.glob: Audit.v external.txt Syntax.vo' 'unsupported dependency'
reject 'Audit.vo Audit.glob: Audit.v Missing.vo' 'untracked dependency'
reject 'Audit.vo Audit.glob: Audit.v Audit.vo' 'cycle at Audit'
# No validated worker supplied: keep rejecting this dependency.
printf '%s\n' "Audit.vo Audit.glob: Audit.v $worker Syntax.vo" 'Syntax.vo Syntax.glob: Syntax.v' > deps
if CPPL_ROCQ_GRAPH_WORKER='' CPPL_ROCQ_GRAPH_WORKER_RAW='' \
    awk -f "$here/rocq-build-graph.awk" modules deps > graph.mk 2> graph.err; then
    echo 'accepted an unvalidated worker' >&2; exit 1
fi
grep -F 'unsupported dependency' graph.err >/dev/null
printf '%s\n' 'Rocq runtime dependency regression tests passed.'
