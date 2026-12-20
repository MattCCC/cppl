#!/usr/bin/env bash
# SPEC: EQ-009 EQ-010 PROOFFAIL-001 REFINE-003 REFINE-009 REFINE-011
# SPEC: REFINE-015 REFINE-017 REFINEOBL-004 ERASE-003 STATUS-001
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/smt.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    directory="$run/$standard"
    mkdir -p "$directory"
    for pass in cold warm; do
        "$CPPL" "-std=$standard" "$FIXTURES/guarded_refinements.cpp" -o "$directory/$pass" \
            --cppl-trust-report "--cppl-emit-projection=$directory/runtime.cpp" \
            "--cppl-proof-cache=$directory/cache" "--cppl-proof-cache-stats=$directory/$pass.stats" \
            "--cppl-emit-evidence=$directory/$pass.evidence" > "$directory/report"
        grep -Eq '^Assumption-free claims: +3$' "$directory/report"
        grep -Eq '^Unresolved obligations: +0$' "$directory/report"
        grep -Eq '^Trusted solvers: +0$' "$directory/report"
        grep -Eq '^Trusted external axioms: +0$' "$directory/report"
        "$CPPL_TOOL" "$directory/$pass.evidence" > "$directory/replay"
        grep -q '^cppl-recheck: 3 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 3 obligations' "$directory/replay"
        "$directory/$pass"
    done
    grep -qx 'recorded 3' "$directory/cold.stats"
    grep -qx 'reused 3' "$directory/warm.stats"
    cmp "$directory/cold.evidence" "$directory/warm.evidence"
    if grep -Eq '\b(law|verified|where|expects|cycle|guarded|assert|__builtin_trap)\b' "$directory/runtime.cpp"; then
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output "$directory/runtime.cpp" -o "$directory/native"
    "$directory/native"

    if "$CPPL" "-std=$standard" "$FIXTURES/negative/guarded_refinements.cpp" -c -o "$directory/bad.o" \
        "--cppl-proof-cache=$directory/cache" "--cppl-emit-evidence=$directory/bad.evidence" > "$directory/log" 2>&1; then
        exit 1
    fi
    test ! -e "$directory/bad.o"
    test ! -e "$directory/bad.evidence"
    grep -q "law 'missing_edge' is not proven" "$directory/log"
    for name in missing_base missing_bound; do
        grep -q "verified function '$name' does not satisfy its contract" "$directory/log"
    done
    test "$(grep -c 'status UNRESOLVED' "$directory/log")" -eq 3
    test "$(grep -c 'counterexample: the goal is false' "$directory/log")" -eq 3
done
