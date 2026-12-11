#!/usr/bin/env bash
# The proof-only mathematical integers @Z and @N (SPEC.md 19.1, RFC 0026):
# every claim of the fixture is proven by the formal core over the integer type
# of width 0, and the program the build produces has no trace of either domain.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/integer-domains.XXXXXX")
for standard in c++17 c++20 c++23; do
    "$CPPL" "-std=$standard" "$FIXTURES/integer_domains.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Laws proven: +11$' "$run/report"
    grep -Eq '^Proof declarations proven: +1$' "$run/report"
    grep -Eq '^Function contracts proven: +4$' "$run/report"
    grep -Eq '^Defined operations proven: +1$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    grep -Eq '^Formal core version: +cppl-core-0\.11\.0$' "$run/report"
    "$run/program"
    # Line markers name source files, whose paths may contain any word.
    program=$(grep -v '^# [0-9]' "$run/runtime.cpp")
    if grep -Eq '@|\$|\bbefore\b' <<< "$program"; then
        echo 'a mathematical domain survived erasure' >&2
        exit 1
    fi
    grep -Fq 'return a + b;' "$run/runtime.cpp"
    grep -Fq 'return a * 2u;' "$run/runtime.cpp"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror \
        "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo 'exact integer reasoning verified with no runtime representation'
