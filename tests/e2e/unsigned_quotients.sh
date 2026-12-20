#!/usr/bin/env bash
# Verify all contracts and run the projection separately with Clang.
set -euo pipefail
mkdir -p "$3"
run=$(mktemp -d "$3/unsigned_quotients.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$1" "-std=$standard" "$2/unsigned_quotients.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +15$' "$run/report"
    grep -Eq '^Laws proven: +4$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    "$run/program"
    for line in 'return static_cast<int>(count * stride);' 'return stride * count;' \
                'const long long amount = count * stride;' 'amount = count * stride;'; do
        grep -Fq "$line" "$run/runtime.cpp"
    done
    "$4" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
