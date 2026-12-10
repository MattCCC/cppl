#!/usr/bin/env bash
# `throw` on verified paths (SPEC.md 33, EXCEPT-001, Annex K.1). A path that
# throws owes no postcondition, every path that returns still owes it, the
# thrown value's evaluation owes its own obligations, and the program keeps
# its C++ exception behavior.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/exceptions.XXXXXX")

for standard in c++17 c++20 c++23; do
    binary="$run/exceptions_$standard"
    report="$run/exceptions_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/exceptions.cpp" -o "$binary" --cppl-trust-report \
        "--cppl-emit-projection=$run/runtime_$standard.cpp" > "$report"

    # SPEC: EXCEPT-001, EXCEPTCONCUR-001
    grep -Eq "^Function contracts proven: +5$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Trusted solvers: +0$" "$report"

    # SPEC: EXCEPT-002, ERASE-003
    # The throws are the program's own, unchanged.
    for written in 'throw std::invalid_argument("negative");' 'throw Error::too_large;' 'throw x + 1;' \
        'throw std::runtime_error("eight of nine");'; do
        if ! grep -Fq -e "$written" "$run/runtime_$standard.cpp"; then
            echo "the runtime program lost: $written" >&2
            exit 1
        fi
    done

    output=$("$binary")
    if [ "$output" != "4 40 10" ]; then
        echo "expected the verified program to print '4 40 10', got '$output'" >&2
        exit 1
    fi
done

echo "throwing paths owe no postcondition, returning paths do, and the program keeps its exceptions"
