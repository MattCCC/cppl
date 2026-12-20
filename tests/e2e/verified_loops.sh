#!/usr/bin/env bash
# SPEC: LOOP-001, LOOP-002, LOOP-005, LOOP-006. Check while and for
# invariants, the one explicit measure and the surviving runtime loops.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/verified-loops.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/verified_loops.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +15$' "$run/report"
    # SPEC: CORRECT-003, CORRECT-006
    # The one function whose loop states a measure terminates, so its contract
    # is total; the loops of the others state none, so theirs are partial.
    grep -Eq '^  partial correctness only: +12$' "$run/report"
    grep -Eq '^Call preconditions proven: +2$' "$run/report"
    grep -Eq '^Loop invariants proven: +34$' "$run/report"
    # A requested termination proof is discharged and reported on its own, apart
    # from the invariants (SPEC.md 23, CORRECT-006).
    grep -Eq '^Loop measures proven: +1$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    "$run/program"
    # Loops, their headers and bodies are the program; invariants are not.
    grep -Fq 'while (i < n)' "$run/runtime.cpp"
    grep -Fq 'for (unsigned i = 0u; i < n; ++i)' "$run/runtime.cpp"
    grep -Fq 'i = bounded_step(i);' "$run/runtime.cpp"
    grep -Fq 'while (left > 0u)' "$run/runtime.cpp"
    grep -Fq 'break;' "$run/runtime.cpp"
    grep -Fq 'continue;' "$run/runtime.cpp"
    if grep -Eq '\b(verified|ensures|expects|invariant|decreases|assert)\b|__cppl' "$run/runtime.cpp"; then
        echo 'formal syntax or runtime checks survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror \
        "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo 'loops verified against their invariants without runtime changes'
