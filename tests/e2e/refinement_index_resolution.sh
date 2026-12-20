#!/usr/bin/env bash
# SPEC: REFINE-008, REFINE-015, DEP-006, TEMPLATE-001, ERASE-003
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/refinement-index-resolution.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/refinement_index_resolution.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +3$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    "$run/program"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
    "$CPPL" "-std=$standard" "$FIXTURES/refinement_index_updates.cpp" -o "$run/updates" \
        --cppl-trust-report "--cppl-emit-projection=$run/updates.ii" > "$run/report"
    grep -Eq '^Function contracts proven: +4$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trust-dependent claims: +0$' "$run/report"
    "$run/updates"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/updates.ii" -o "$run/native"
    "$run/native"
    for twin in refinement_index_wrong_static refinement_index_static_receiver refinement_index_initializer_family \
        refinement_index_initializer_effect refinement_index_updates; do
        status=0
        "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/negative/$twin.cpp" \
            -o "$run/$twin" > "$run/$twin.log" 2>&1 || status=$?
        if [ "$status" -eq 0 ] || [ -e "$run/$twin" ] || grep -qE 'PROVEN|C\+\+L Trust Report|\[internal\]' "$run/$twin.log"; then
            cat "$run/$twin.log" >&2
            exit 1
        fi
        case "$twin" in
            refinement_index_wrong_static)
                grep -F 'does not satisfy its contract' "$run/$twin.log" ;;
            refinement_index_static_receiver)
                grep -Ei 'refinement|index|does not satisfy its contract' "$run/$twin.log" ;;
            refinement_index_initializer_effect)
                grep -F 'default member initializer is not a constant' "$run/$twin.log" ;;
            refinement_index_updates)
                grep -F "verified function 'too_large' does not satisfy its contract" "$run/$twin.log"
                grep -F "verified function 'outside_steps' does not satisfy its contract" "$run/$twin.log" ;;
            refinement_index_initializer_family)
                grep -Ei 'not shown to satisfy refinement type|does not satisfy its contract' "$run/$twin.log" ;;
        esac
    done
done
