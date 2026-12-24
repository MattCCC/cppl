#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
context() { bash scripts/cppl-context "$@"; }
context math | { grep -Eq '^[1-9][0-9]* laws$' && cat > /dev/null; }
context math --backlog | { grep -Eq '^proof [1-9][0-9]*$' && cat > /dev/null; }
bash tools/math/backlog.sh verify
context math kernel-rejection --backlog | grep -Fx 'Next page --offset 12'
if context math square --backlog --detail; then exit 1; fi
context math square | grep -Fx 'integers.hpp math_Z_square_nonneg'
context math math_Z_square_nonneg --detail | grep -F 'proves ((0 <= (a * a)))'
context math math_ | grep -Fx 'Next page --offset 12'
if context math square --detail; then exit 1; fi
if output=$(context math square --budget 5) || [[ -n $output ]]; then exit 1; fi
context locks | { grep -Eq '^tools/formal/audit/specification.lock [1-9][0-9]*$' && cat > /dev/null; }
context locks BoundedKernel.bounded_kernel_sound | grep -E ' BoundedKernel\.bounded_kernel_sound$'
context locks Certificate.add_coeff --detail | { grep -Eq ' Certificate\.add_coeff [a-f0-9]{64}$' && cat > /dev/null; }
context mutations kernel/src/check.cpp | grep -F ' reflexivity-equality kernel/src/check.cpp'
context mutations recorded-law-premise-order --detail | { grep -q 'CompilationReplay.v' && cat > /dev/null; }
context mutations divide-sign --detail | { grep -q 'semantics/mutations.tsv' && cat > /dev/null; }
context locks Kernel | grep -F 'Showing 15 of'
if context mutations reflexivity --detail; then exit 1; fi
if output=$(context locks Kernel --budget 20); then
    exit 1
else
    [[ $? == 3 && -z $output ]]
fi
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
    matches=$(context symbol BoundedKernel.bounded_kernel_sound)
    [[ $matches == *'statements.lock:'* && ! $matches =~ statements.lock:[0-9]+:[^[:space:]]+[[:blank:]][a-f0-9]{64} ]]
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
