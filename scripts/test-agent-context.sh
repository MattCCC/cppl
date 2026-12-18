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
