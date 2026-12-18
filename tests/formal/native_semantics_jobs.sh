#!/usr/bin/env bash
# The M7 host and mutation checks share a worker budget. Exercise the
# queue with shell builtins, including failure before and after the cap.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
lib="$root/tools/formal/native_semantics_lib.sh"
CPPL_SEMANTICS_JOBS=1
source "$lib"

pids=()
for i in 1 2 3; do
    semantic_submit pids true
    (("${#pids[@]}" == 1))
done
semantic_wait "${pids[@]}"
pids=()
semantic_jobs=2
semantic_submit pids false
semantic_submit pids true
if semantic_submit pids true; then echo 'lost failed compiler at worker limit' >&2; exit 1; fi
(("${#pids[@]}" == 0))
semantic_submit pids true
semantic_submit pids false
if semantic_wait "${pids[@]}"; then echo 'lost failed compiler in final batch' >&2; exit 1; fi

for budget in 1 2 3 8 256; do
    for limit in 1 2 4 32; do
        semantic_jobs=$budget
        CPPL_SEMANTICS_MUTANTS=$limit
        semantic_mutation_budget
        ((semantic_jobs >= 1 && semantic_jobs <= 2))
        ((semantic_mutants >= 1 && semantic_mutants <= limit))
        ((semantic_mutants * semantic_jobs <= budget))
    done
done
for bad in 0 257 -1 abc; do
    if (CPPL_SEMANTICS_JOBS=$bad; source "$lib") 2>/dev/null; then
        echo "accepted invalid worker budget $bad" >&2
        exit 1
    fi
done
if (CPPL_SEMANTICS_MUTANTS=0; semantic_mutation_budget) 2>/dev/null; then
    echo 'accepted zero mutation workers' >&2
    exit 1
fi
echo 'Native semantics worker limits and compiler failure propagation passed.'
