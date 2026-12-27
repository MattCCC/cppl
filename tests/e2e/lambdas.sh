#!/usr/bin/env bash
# Lambdas in verified bodies, verified and run (SPEC.md B.23 EXPR-029, F.13,
# N.71 COVERAGE-071, N.72 COVERAGE-072, X.78 CONSTRUCT-078).
#
# Every function in fixtures/lambdas.cpp calls a lambda, whose body is verified
# where each call stands, as Clang resolved the call; each is one step inside
# the claim its twin in fixtures/negative/lambda_false_claims.cpp makes. The
# counts are asserted because a call passed over would otherwise look like one
# that was proven. The program then runs and checks the values its contracts
# state; the erased program, compiled by Clang alone, runs the same, with every
# lambda as written.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/lambdas.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

# SPEC: CLASS-012, CLASS-015, EXPR-029. A static operator has no implicit
# object parameter. Its first written argument still binds parameter zero.
for standard in c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/lambda_static.cpp" -o "$run/static" \
        --cppl-trust-report "--cppl-emit-projection=$run/static.cpp" > "$run/report"
    expect '^Function contracts proven: +4$'
    expect '^  assumption-free: +4$'
    expect '^Unresolved obligations: +0$'
    "$run/static"
    grep -Fq '[](auto& value, auto step) static' "$run/static.cpp"
    "$CLANG" "-std=$standard" -O2 "$run/static.cpp" -o "$run/static-erased"
    "$run/static-erased"
done

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/lambda_updates.cpp" -o "$run/updates" \
        --cppl-trust-report "--cppl-emit-projection=$run/updates.cpp" > "$run/report"
    expect '^Function contracts proven: +4$'
    expect '^Assumption-free claims: +4$'
    expect '^Unresolved obligations: +0$'
    "$run/updates"
    "$CLANG" "-std=$standard" -O2 "$run/updates.cpp" -o "$run/updates-erased"
    "$run/updates-erased"

    # Copies fork the current private state and retain reference bindings.
    "$CPPL" "-std=$standard" "$FIXTURES/lambda_copies.cpp" -o "$run/copies" \
        --cppl-trust-report "--cppl-emit-projection=$run/copies.cpp" > "$run/report"
    expect '^Function contracts proven: +10$'
    expect '^  assumption-free: +10$'
    test "$(grep -c 'refinement membership refined_record -> Ordered' "$run/report")" -eq 2
    expect '^Unresolved obligations: +0$'
    "$run/copies"
    grep -Fq 'auto other = next;' "$run/copies.cpp"
    "$CLANG" "-std=$standard" -O2 "$run/copies.cpp" -o "$run/copies-erased"
    "$run/copies-erased"

    # SPEC: EXPR-015, EXPR-029. Only the chosen arm can run the call.
    "$CPPL" "-std=$standard" "$FIXTURES/lambda_choices.cpp" -o "$run/choices" \
        --cppl-trust-report "--cppl-emit-projection=$run/choices.cpp" > "$run/report"
    expect '^Function contracts proven: +6$'
    expect '^  assumption-free: +6$'
    expect '^Unresolved obligations: +0$'
    "$run/choices"
    grep -Fq 'skip || set()' "$run/choices.cpp"
    "$CLANG" "-std=$standard" -O2 "$run/choices.cpp" -o "$run/choices-erased"
    "$run/choices-erased"

    # SPEC: EXPR-015, EXPR-029. A selector may itself call a lambda.
    "$CPPL" "-std=$standard" "$FIXTURES/lambda_routes.cpp" -o "$run/routes" \
        --cppl-trust-report "--cppl-emit-projection=$run/routes.cpp" > "$run/report"
    expect '^Function contracts proven: +7$'
    expect '^  assumption-free: +7$'
    expect '^Unresolved obligations: +0$'
    "$run/routes"
    grep -Fq 'left ? visit(11u) : visit(23u)' "$run/routes.cpp"
    "$CLANG" "-std=$standard" -O2 "$run/routes.cpp" -o "$run/routes-erased"
    "$run/routes-erased"

    # SPEC: EXPR-029, LOOP-005, COVERAGE-071, COVERAGE-072
    "$CPPL" "-std=$standard" "$FIXTURES/lambda_state.cpp" -o "$run/state" \
        --cppl-trust-report "--cppl-emit-projection=$run/state.cpp" > "$run/report"
    expect '^Function contracts proven: +8$'
    expect '^  assumption-free: +8$'
    expect '^Unresolved obligations: +0$'
    "$run/state"
    grep -Fq '[n = x](auto delta) mutable' "$run/state.cpp"
    "$CLANG" "-std=$standard" -O2 "$run/state.cpp" -o "$run/state-erased"
    "$run/state-erased"

    # SPEC: EXPR-029, CONSTRUCT-078, TEMPLATE-001, TEMPLATE-003, REFINE-010
    "$CPPL" "-std=$standard" "$FIXTURES/lambda_initializers.cpp" -o "$run/initializers" \
        --cppl-trust-report "--cppl-emit-projection=$run/initializers.cpp" > "$run/report"
    expect '^Function contracts proven: +8$'
    expect '^  assumption-free: +8$'
    expect '^Loop measures proven: +1$'
    expect '^Unresolved obligations: +0$'
    "$run/initializers"
    grep -Fq '[n = x, &x]' "$run/initializers.cpp"
    grep -Fq '[&r = i]() mutable' "$run/initializers.cpp"
    "$CLANG" "-std=$standard" -O2 "$run/initializers.cpp" -o "$run/initializers-erased"
    "$run/initializers-erased"

    "$CPPL" "-std=$standard" "$FIXTURES/lambdas.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: CONSTRUCT-078, COVERAGE-071, COVERAGE-072, TEMPLATE-001
    # One contract for each function, `successor` once for each of its two
    # specializations; `marked_in_loop` rests on the std::array model and
    # `pushed_in_loop` on the std::vector model, and every other is proven
    # with no assumption.
    expect '^Function contracts proven: +40$'
    expect '^  partial correctness only: +0$'
    expect '^  assumption-free: +38$'
    expect '^Library-model-dependent claims: +2$'
    expect '^  contract of marked_in_loop '
    expect '^  contract of pushed_in_loop '
    # `through_callee`'s lambda owes `positive` its precondition.
    expect '^Call preconditions proven: +1$'
    # Each signed addition, subtraction, multiplication and negation the
    # lambdas' bodies and their callers perform.
    expect '^Defined operations proven: +39$'
    expect '^Loop invariants proven: +24$'
    expect '^Loop measures proven: +7$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: RUNTIMECHECK-009, ERASE-003
    # The lambdas are the program's own, unchanged, and nothing checks them.
    awk '/^# [0-9]+ "/ { own = index($0, "lambdas.cpp\"") > 0; next } own { print }' \
        "$run/runtime.cpp" > "$run/own.cpp"
    for written in 'auto add = [base](int y) {' 'auto add = [&base](int y) {' 'auto copy_all = [=]() {' \
        'auto refer_all = [&]() {' 'auto mix = [&, a]() {' 'auto plus = [n = y + 5](int z) {' \
        'auto next = [x = x + 1]() {' 'auto next = [this]() {' 'auto twice = [](auto v) {' \
        'auto sum = [](auto... values) {' 'return [x]() {' '}();' 'auto plus = [](int v, int w = 3) {' \
        'auto widen = [](int v) -> long {' 'auto second = [value, &first]() {' 'return next(next(x));' \
        'while (step())' 'for (; i < n; i = next(i))' 'auto add = [&values]() {'; do
        if ! grep -Fq -e "$written" "$run/own.cpp"; then
            echo "the runtime program lost: $written" >&2
            exit 1
        fi
    done
    if grep -Eq '\b(verified|ensures|expects|invariant|decreases|assert|abort|__builtin_trap)\b' "$run/own.cpp"; then
        echo 'formal syntax or a runtime check survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo 'lambdas verified where each is called, with the runtime program unchanged'
