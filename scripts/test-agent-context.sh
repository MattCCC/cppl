#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
context() { bash scripts/cppl-context "$@"; }
rules=$(context feature termination --rules)
grep -Fxq '## TERMINATION-001' <<<"$rules"
grep -Fxq '## CONTRACT-003' <<<"$rules"
context feature case-analysis --rules | grep -F '**[TCB-DECOMP-001]**'
context feature termination --tests | grep -Fx 'tests/negative/termination.sh'
context implementation termination | grep -Fx '## termination'
context tests termination | grep -Fx '### termination'
if context feature ../termination; then exit 1; fi
if output=$(context feature termination --rules --budget 10); then
    exit 1
else
    [[ $? == 3 && -z $output ]]
fi
if result=$(sh scripts/agent-log.sh probe sh -c 'echo "error: sample"; exit 17'); then
    exit 1
else
    [[ $? == 17 && $result == *'error: sample'* ]]
fi
echo 'ok: context extraction, budget, path rejection and failure status'

# Simulate a minimal checkout even on hosts with local accelerators.
(
    bin=$(mktemp -d)
    trap 'rm -rf -- "$bin"' EXIT
    for tool in bash dirname git mktemp rm cat awk grep wc paste; do
        ln -s "$(type -P "$tool")" "$bin/$tool"
    done
    export PATH="$bin"
    bash scripts/agent-tools.sh
    context symbol TERMINATION-001 | grep '^docs/SPEC.md:' >/dev/null
    context symbol 'cppl_missing_symbol_'"$$" | grep -Fx 'No literal matches.'
    bash scripts/measure-agent-context.sh HEAD | grep -Fx 'Skipping optional graph benchmark'
)
echo 'ok: navigation, diagnostics and measurements without RTK or graph'
bash scripts/test-rocq-context.sh

# Advisory prompts. File names alone cannot determine review sufficiency.
paths=$(git diff --name-only --no-renames HEAD --)
paths+=$'\n'$(git ls-files --others --exclude-standard)
if grep -q '^kernel/' <<<"$paths"; then
    echo 'REVIEW kernel soundness, TCB, negative tests and mutation coverage'
fi
if grep -q '^docs/SPEC.md$' <<<"$paths" && ! grep -q '^docs/agent/features/' <<<"$paths"; then
    echo 'REVIEW specification changed without manifest edits'
fi
if grep -Eq '^(kernel|compiler|clang|vir)/' <<<"$paths" && ! grep -q '^tests/' <<<"$paths"; then
    echo 'REVIEW implementation changed without test edits'
fi
message=$(git log -1 --format=%B)
if [[ $message == *$'\n'* || ! $message =~ ^[a-z]+:\ .+ ]]; then
    echo 'REVIEW HEAD commit must use one line in type: title format'
fi
