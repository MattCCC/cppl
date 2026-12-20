#!/usr/bin/env bash
# SPEC: SPECEXPR-006, SPECEXPR-003, PURE-008, TERMINATION-006
# Verified pure functions whose bodies the formal core does not unfold -- a
# measured loop, branches, a measured recursion, a function calling one of
# them, one declared before another's contract applies it -- applied in
# contract clauses as the value each one's checked contract characterizes,
# verified and run (fixtures/characterized_applications.cpp): in a
# postcondition beside the call it describes, at equal arguments, under a
# premise that selects its precondition, in a precondition supposed on entry
# and owed at a call, and as another application's argument. Every contract is
# proven in each standard with nothing trusted, the program checks what each
# function computes, and the erased program, compiled by Clang alone, runs the
# same. The twins are negative/characterized_applications.sh.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/characterized-applications.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/characterized_applications.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report" 2>&1 || {
        echo "the fixture was not verified in $standard" >&2
        cat "$run/report" >&2
        exit 1
    }
    expect '^Function contracts proven: +17$'
    expect '^  partial correctness only: +0$'
    expect '^Unresolved obligations: +0$'
    expect '^Trust-dependent claims: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    # Each claim applying a characterized function rests on that function's
    # contract, which is proven here, and on nothing assumed.
    expect '^  contract of scaled \(.*\), identity [0-9a-f]+$'
    expect '^  contract of nested \(.*\), identity [0-9a-f]+$'
    "$run/program"

    # SPEC: ERASE-003
    if grep -Eq '\b(verified|ensures|expects|invariant|decreases|assert|abort|__builtin_trap)\b' "$run/runtime.cpp"; then
        echo 'formal syntax or a runtime check survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo "a contract clause applies a verified pure function as the value its checked contract characterizes"
