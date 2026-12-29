#!/usr/bin/env bash
# What a lambda in a verified body cannot let through (SPEC.md B.23 EXPR-029,
# F.13, N.71 COVERAGE-071, N.72 COVERAGE-072, X.78 CONSTRUCT-078).
#
# `lambda_false_claims` makes, for each function of `fixtures/lambdas.cpp`
# (driven by `e2e/lambdas.sh`), one claim past what C++ computes where its
# lambda is called, and each is refused for that reason at its own line.
# `lambda_refusals` uses, one function each, every form of lambda this
# implementation does not model, and each is refused by name: a closure that
# escapes, two unordered calls of a mutable closure, recursion, the captures, the
# parameters, the results and the statements of a body that are not modeled, a
# call where C++ evaluates it on some paths only or in an order it does not
# fix, a destructor around a call or in its body, and the standard library's
# algorithms and `std::function`. Every error is pinned: a unit refused for
# more reasons than its cases state is refused for a reason no case checks.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(cd "$(mktemp -d "$WORK/lambdas.XXXXXX")" && pwd)

refuse() {
    local name="$1"
    shift
    local status=0
    (cd "$FIXTURES" && "$CPPL" "-std=${STANDARD:-c++20}" --cppl-trust-report "$name.cpp" -o "$run/$name") \
        > "$run/$name.log" 2>&1 || status=$?

    if [ "$status" -ne 1 ]; then
        echo "$name ended with status $status, not a refusal" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic errors=0
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
        case "$diagnostic" in
        *'error ['*) errors=$((errors + 1)) ;;
        esac
    done
    if [ "$(grep -c 'error \[' "$run/$name.log")" -ne "$errors" ]; then
        echo "$name was refused for more reasons than its cases state" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# SPEC: CLASS-012, CLASS-015, EXPR-029
STANDARD=c++23 refuse lambda_static \
    "error [proof-failure]: verified function 'wrong' does not satisfy its contract" \
    "error [kernel-rejection]: an operation in verified function 'overflow' is not shown to have defined behavior: signed overflow" \
    "error [kernel-rejection]: return path 'stale path 1' does not satisfy its contract" \
    "error [proof-failure]: verified function 'wrong_constant' does not satisfy its contract"

# SPEC: EXPR-029, EXPR-002, TEMPLATE-003, REFINE-010, LOOP-001
for standard in c++17 c++20 c++23 c++26; do
    STANDARD="$standard" refuse lambda_updates \
        "error [proof-failure]: verified function 'repeated' does not satisfy its contract" \
        "error [proof-failure]: verified function 'wrong_snapshot' does not satisfy its contract" \
        "error [kernel-rejection]: an operation in verified function 'overflow' is not shown to have defined behavior: signed overflow" \
        "error [kernel-rejection]: an operation in verified function 'no_value' is not shown to have defined behavior: read of an uninitialized local" \
        "error [unsupported-semantics]: verified function 'unordered'" \
        "error [kernel-rejection]: return path 'lost_update path 1' does not satisfy its contract"

    STANDARD="$standard" refuse lambda_copies \
        "error [proof-failure]: verified function 'copy_record' does not satisfy its contract" \
        "error [proof-failure]: verified function 'wrong_snapshot' does not satisfy its contract" \
        "error [kernel-rejection]: return path 'Receiver::wrong_receiver path 1' does not satisfy its contract" \
        "lambda_copies.cpp:129:9: error [kernel-rejection]: this value is not shown to satisfy refinement type 'Ordered'" \
        "lambda_copies.cpp:140:45: error [kernel-rejection]: this value is not shown to satisfy refinement type 'Ordered'" \
        "error [proof-failure]: verified function 'reset' does not satisfy its contract" \
        "error [proof-failure]: verified function 'shared_state' does not satisfy its contract" \
        "error [kernel-rejection]: return path 'lost_reference path 1' does not satisfy its contract" \
        "error [kernel-rejection]: return path 'carried path 2' does not satisfy its contract" \
        "error [unsupported-semantics]: verified function 'conflicting' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes" \
        "error [unsupported-semantics]: verified function 'escapes' has a body this implementation cannot state as a value: closure 'other' is named inside the unsafe block"
    STANDARD="$standard" refuse lambda_choices \
        "error [kernel-rejection]: an operation in verified function 'bad_guard' is not shown to have defined behavior: division by zero" \
        "error [kernel-rejection]: return path 'bad_guard path 2' does not satisfy its contract" \
        "error [kernel-rejection]: return path 'lost_effect path 2' does not satisfy its contract" \
        "error [kernel-rejection]: return path 'wrong_arm path 2' does not satisfy its contract" \
        "error [proof-failure]: return path 'double_call path 2' does not satisfy its contract" \
        "error [proof-failure]: verified function 'double_call' does not satisfy its contract" \
        "error [proof-failure]: return path 'stale_condition path 1' does not satisfy its contract" \
        "error [proof-failure]: return path 'stale_condition path 2' does not satisfy its contract" \
        "error [proof-failure]: verified function 'stale_condition' does not satisfy its contract"
    # SPEC: EXPR-015, EXPR-029, ARITH-009. Dropping an effect, selecting
    # the wrong route or forgetting private state would hide these failures.
    STANDARD="$standard" refuse lambda_routes \
        "error [kernel-rejection]: return path 'lost_nested_write path 1' does not satisfy its contract" \
        "error [kernel-rejection]: return path 'lost_nested_write path 2' does not satisfy its contract" \
        "error [kernel-rejection]: return path 'swapped_test path 1' does not satisfy its contract" \
        "error [kernel-rejection]: return path 'swapped_test path 4' does not satisfy its contract" \
        "error [kernel-rejection]: an operation in verified function 'zero_on_route' is not shown to have defined behavior: division by zero" \
        "error [proof-failure]: return path 'reset_private_state path 1' does not satisfy its contract" \
        "error [proof-failure]: return path 'reset_private_state path 2' does not satisfy its contract" \
        "error [proof-failure]: verified function 'reset_private_state' does not satisfy its contract" \
        "error [proof-failure]: return path 'dropped_negation path 1' does not satisfy its contract" \
        "error [proof-failure]: return path 'dropped_negation path 2' does not satisfy its contract" \
        "error [proof-failure]: verified function 'dropped_negation' does not satisfy its contract"
    STANDARD="$standard" refuse lambda_state \
        "error [proof-failure]: verified function 'forgotten' does not satisfy its contract" \
        "error [proof-failure]: verified function 'stale_init' does not satisfy its contract" \
        "error [kernel-rejection]: return path 'original path 1' does not satisfy its contract" \
        "error [unsupported-semantics]: verified function 'unordered_calls' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes" \
        "error [kernel-rejection]: return path 'loop_copy path 2' does not satisfy its contract" \
        "error [kernel-rejection]: return path 'loop_init path 2' does not satisfy its contract" \
        "error [kernel-rejection]: an operation in verified function 'overflow' is not shown to have defined behavior: signed overflow"
    STANDARD="$standard" refuse lambda_initializers \
        "error [unsupported-semantics]: verified function 'unordered' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes" \
        "error [kernel-rejection]: return path 'stale path 1' does not satisfy its contract" \
        "error [kernel-rejection]: return path 'stale_copy path 1' does not satisfy its contract" \
        "error [kernel-rejection]: an operation in verified function 'shift_once' is not shown to have defined behavior: signed overflow" \
        "error [kernel-rejection]: this value is not shown to satisfy refinement type 'Small'" \
        "error [kernel-rejection]: loop invariant 'carried loop at line 52 invariant 1' is not preserved by an iteration"
done

# SPEC: CONSTRUCT-078, EXPR-029, COVERAGE-071, COVERAGE-072, REFINEOBL-002
# One false claim for each accepted function: a copy claimed to see a later
# write and a reference capture claimed not to, writes miscounted, an
# init-capture claimed to see a later write or to be what it shadows, a copy
# claimed reached through a reference parameter, a member write through `this`
# claimed absent, a generic lambda's addition and a negation past `int`, a
# default argument, a conversion and a refined parameter claimed past what they
# are, an assignment claimed before the call it assigns, a callee's
# precondition unmet, nested lambdas' copies confused, a template's lambda
# owing its subtraction, an element written past a container's end, and calls
# in branches, loops, a loop's condition and its increment claimed to do other
# than they do, and a vector a lambda grows in a loop claimed left empty.
refuse lambda_false_claims \
    "lambda_false_claims.cpp:19:12: error [kernel-rejection]: return path 'copied_before_write path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:32:12: error [kernel-rejection]: return path 'referenced_after_write path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:46:12: error [kernel-rejection]: return path 'written_twice path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:63:12: error [kernel-rejection]: return path 'capture_defaults path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:83:26: error [kernel-rejection]: return path 'mixed_defaults path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:96:12: error [kernel-rejection]: return path 'init_captured path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:107:12: error [kernel-rejection]: return path 'shadowing_init path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:121:12: error [proof-failure]: verified function 'reference_to_copy' does not satisfy its contract" \
    "lambda_false_claims.cpp:134:12: error [proof-failure]: verified function 'copy_beside_reference' does not satisfy its contract" \
    "lambda_false_claims.cpp:148:12: error [proof-failure]: verified function 'aliased_capture' does not satisfy its contract" \
    "lambda_false_claims.cpp:162:9: error [kernel-rejection]: return path 'Account::peek path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:174:6: error [kernel-rejection]: return path 'Account::deposit path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:182:16: error [kernel-rejection]: an operation in verified function 'generic' is not shown to have defined behavior: signed overflow: 'v#0 + v#0' on the signed type 'int' is not shown to stay within 'int'" \
    "lambda_false_claims.cpp:195:12: error [kernel-rejection]: return path 'variadic path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:203:12: error [kernel-rejection]: return path 'immediately_invoked path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:216:12: error [kernel-rejection]: return path 'defaulted path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:227:12: error [proof-failure]: verified function 'widened' does not satisfy its contract" \
    "lambda_false_claims.cpp:240:17: error [kernel-rejection]: this value is not shown to satisfy refinement type 'Positive'" \
    "lambda_false_claims.cpp:238:16: error [kernel-rejection]: this value is not shown to satisfy refinement type 'Positive'" \
    "lambda_false_claims.cpp:240:12: error [proof-failure]: verified function 'refined' does not satisfy its contract" \
    "lambda_false_claims.cpp:249:20: error [kernel-rejection]: an operation in verified function 'magnitude' is not shown to have defined behavior: signed overflow: '-v#0' on the signed type 'int' is not shown to stay within 'int'" \
    "lambda_false_claims.cpp:269:12: error [proof-failure]: return path 'early_void path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:259:5: error [proof-failure]: verified function 'early_void' does not satisfy its contract" \
    "lambda_false_claims.cpp:281:2: error [kernel-rejection]: return path 'bumped path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:295:12: error [kernel-rejection]: return path 'assigned_over path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:306:12: error [kernel-rejection]: return path 'nested_calls path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:322:16: error [proof-failure]: call-site precondition for 'through_callee -> positive' is not proven" \
    "lambda_false_claims.cpp:324:12: error [proof-failure]: verified function 'through_callee' does not satisfy its contract" \
    "lambda_false_claims.cpp:338:12: error [kernel-rejection]: return path 'nested_lambdas path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:352:12: error [kernel-rejection]: return path 'parameter_captured path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:368:12: error [kernel-rejection]: return path 'two_copies path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:385:12: error [kernel-rejection]: return path 'read_through_another path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:396:16: error [kernel-rejection]: an operation in verified function 'successor' is not shown to have defined behavior: signed overflow: 'x - 1' on the signed type 'int' is not shown to stay within 'int'" \
    "lambda_false_claims.cpp:398:12: error [kernel-rejection]: return path 'successor path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:412:12: error [proof-failure]: return path 'in_condition path 2' does not satisfy its contract" \
    "lambda_false_claims.cpp:404:5: error [proof-failure]: verified function 'in_condition' does not satisfy its contract" \
    "lambda_false_claims.cpp:432:12: error [kernel-rejection]: return path 'closure_in_branches path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:432:12: error [kernel-rejection]: return path 'closure_in_branches path 2' does not satisfy its contract" \
    "lambda_false_claims.cpp:444:5: error [kernel-rejection]: loop invariant 'counted loop at line 444 invariant 2' is not preserved by an iteration" \
    "lambda_false_claims.cpp:463:5: error [kernel-rejection]: loop invariant 'copied_before_loop loop at line 463 invariant 3' is not preserved by an iteration" \
    "lambda_false_claims.cpp:488:12: error [kernel-rejection]: return path 'created_in_loop path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:498:15: error [kernel-rejection]: law 'marked_in_loop element index' is not proven" \
    "lambda_false_claims.cpp:525:12: error [kernel-rejection]: return path 'stepped_condition path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:537:5: error [kernel-rejection]: loop invariant 'stepped_increment loop at line 537 invariant 1' is not preserved by an iteration" \
    "lambda_false_claims.cpp:539:20: error [kernel-rejection]: loop measure 'stepped_increment loop at line 537 measure' is not shown to decrease on every iteration" \
    "lambda_false_claims.cpp:562:12: error [kernel-rejection]: return path 'pushed_in_loop path 1' does not satisfy its contract" \
    "lambda_false_claims.cpp:19:12: note: counterexample: the goal is false when x = 0" \
    "lambda_false_claims.cpp:174:6: note: counterexample: the goal is false when this->balance = 0, amount = 1" \
    "lambda_false_claims.cpp:182:16: note: counterexample: the goal is false when x = -2147483648" \
    "lambda_false_claims.cpp:203:12: note: counterexample: the goal is false when x = 1" \
    "lambda_false_claims.cpp:281:2: note: counterexample: the goal is false when out = 0" \
    "lambda_false_claims.cpp:385:12: note: counterexample: the goal is false when x = 0" \
    "lambda_false_claims.cpp:412:12: note: counterexample: the goal is false when x = 100"

# SPEC: CONSTRUCT-078, EXPR-029, EXPR-002, EXPR-015, CLASS-005, UNSAFE-003, R.16, COVERAGE-071, STDOBL-027, STDOBL-043
# Each form this implementation does not model, refused by name, a lambda in a
# specification among them: a clause and a `pure` function's definition.
refuse lambda_refusals \
    "lambda_refusals.cpp:34:14: error [unsupported-semantics]: verified function 'mutable_lambda' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes" \
    "lambda_refusals.cpp:47:14: error [unsupported-semantics]: verified function 'copied_closure' has a body this implementation cannot state as a value: closure 'same' is named at line 54 outside a call or local copy: an escaping closure may be called where what it captured no longer exists, which is not modeled (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:58:14: error [unsupported-semantics]: verified function 'passed_closure' has a body this implementation cannot state as a value: closure 'same' is named at line 65 outside a call or local copy: an escaping closure may be called where what it captured no longer exists, which is not modeled (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:68:14: error [unsupported-semantics]: verified function 'recursive_closure' has a body this implementation cannot state as a value: closure 'count' is named at line 75 outside a call or local copy: an escaping closure may be called where what it captured no longer exists, which is not modeled (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:79:14: error [unsupported-semantics]: verified function 'unsafe_call' has a body this implementation cannot state as a value: closure 'same' is named inside the unsafe block at line 87, which may change what it holds (SPEC.md CONSTRUCT-078, UNSAFE-003)" \
    "lambda_refusals.cpp:94:14: error [unsupported-semantics]: verified function 'returned_closure' has a body this implementation cannot state as a value: the lambda at line 98 returns '" \
    "lambda_refusals.cpp:108:14: error [unsupported-semantics]: verified function 'reference_init_capture' has a body this implementation cannot state as a value: the lambda at line 113 binds its init-capture '&r' to something other than a variable, a member or an element at a constant index, which is not modeled; bind a reference local to it before the lambda and capture that (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:119:14: error [unsupported-semantics]: verified function 'acting_init_capture' has a body this implementation cannot state as a value: the lambda at line 123 initializes its init-capture 'n' with an expression that does more than compute a value, which is not modeled (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:132:18: error [unsupported-semantics]: verified function 'Counter::peek' has a body this implementation cannot state as a value: the lambda at line 136 captures '*this' by copy, which holds a 'mutable' member: what a call writes to it is kept for the next call, which is not modeled (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:144:14: error [unsupported-semantics]: verified function 'pack_capture' has a body this implementation cannot state as a value: the lambda at line 147 initializes its init-capture 'held' with an expression that does more than compute a value, which is not modeled (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:154:14: error [unsupported-semantics]: verified function 'aliased_class_copy' has a body this implementation cannot state as a value: the lambda at line 159 captures 'alias' by copy, of type 'Pair &'; a copy is modeled for an integer, a floating value, 'bool', an enumeration or an object tracked member by member only (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:166:14: error [unsupported-semantics]: verified function 'uninitialized_copy' has a body this implementation cannot state as a value: the lambda at line 171 captures 'y' by copy where it may not hold a value yet, which is not modeled (SPEC.md DEFINEDBEHAVIOR-010)" \
    "lambda_refusals.cpp:179:14: error [unsupported-semantics]: verified function 'array_reference' has a body this implementation cannot state as a value: reference parameter 'cells' of the lambda at line 183 binds a base of an object, or an object that is or holds an array, which is not modeled; capture the object by reference instead (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:191:14: error [unsupported-semantics]: verified function 'reference_result' has a body this implementation cannot state as a value: the lambda at line 196 returns '" \
    "lambda_refusals.cpp:204:19: error [unsupported-semantics]: verified function 'written_argument' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" \
    "lambda_refusals.cpp:218:14: error [unsupported-semantics]: verified function 'switching_body' has a body this implementation cannot state as a value: the lambda called at line 230 reaches the end of its body without returning a value, which is undefined behavior (C++ [stmt.return])" \
    "lambda_refusals.cpp:233:14: error [unsupported-semantics]: verified function 'throwing_body' has a body this implementation cannot state as a value: the lambda at line 237 has a 'throw' or a 'try' in its body, which is not modeled where a lambda is called (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:246:14: error [unsupported-semantics]: verified function 'jumping_body' has a body this implementation cannot state as a value: the lambda at line 250 has a 'goto' or a label in its body, which is not modeled where a lambda is called (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:258:14: error [unsupported-semantics]: verified function 'unsafe_body' has a body this implementation cannot state as a value: the lambda at line 262 has a ghost declaration, an unsafe block or a path marker in its body, which is not modeled where a lambda is called (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:272:14: error [unsupported-semantics]: verified function 'c_variadic' has a body this implementation cannot state as a value: the lambda at line 276 takes a C variadic argument list, which is not modeled (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:288:12: error [kernel-rejection]: return path 'invoked_init_capture path 1' does not satisfy its contract" \
    "lambda_refusals.cpp:293:14: error [unsupported-semantics]: verified function 'invoked_writing_argument' has a body this implementation cannot state as a value: an argument of a lambda called where it is written has a side effect, which is not modeled; write it as a statement of its own (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:305:14: error [unsupported-semantics]: verified function 'unbounded_beside_call' has a body this implementation cannot state as a value: a lambda whose body calls a function or reaches storage through a pointer or 'this' is called in an expression that also calls one or reaches storage such a body may reach, in an order C++ does not fix; call it in a statement of its own (SPEC.md EXPR-002, CONSTRUCT-078)" \
    "lambda_refusals.cpp:316:14: error [unsupported-semantics]: verified function 'missing_return' has a body this implementation cannot state as a value: the lambda called at line 325 reaches the end of its body without returning a value, which is undefined behavior (C++ [stmt.return])" \
    "lambda_refusals.cpp:329:15: error [unsupported-semantics]: verified function 'conditional_operand' has a body this implementation cannot state as a value: a lambda called in an operand C++ evaluates only on some paths, the right operand of '&&' or '||' or an arm of '?:', or in one whose evaluation is not modeled, is not modeled; call it in a statement of its own (SPEC.md EXPR-015, CONSTRUCT-078)" \
    "lambda_refusals.cpp:340:14: error [unsupported-semantics]: verified function 'unsequenced_write' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" \
    "lambda_refusals.cpp:353:19: error [unsupported-semantics]: verified function 'destroyed_around' has a body this implementation cannot state as a value: the lambda at line 358 is called while local 'lock', whose destructor this body runs, is alive, which is not modeled (SPEC.md CLASS-005, CONSTRUCT-078)" \
    "lambda_refusals.cpp:364:19: error [unsupported-semantics]: verified function 'destroyed_inside' has a body this implementation cannot state as a value: the lambda at line 368 declares local 'lock', whose destructor would run where its body ends, which is not modeled where a lambda is called (SPEC.md CLASS-005, CONSTRUCT-078)" \
    "lambda_refusals.cpp:378:14: error [unsupported-semantics]: verified function 'defaulted_reference' has a body this implementation cannot state as a value: the default argument of reference parameter 'v' of '" \
    "lambda_refusals.cpp:392:5: error [unsupported-semantics]: the postcondition of verified function 'clause_lambda' is not modeled by this implementation: a lambda's call operator is not modeled in a contract clause or in the definition of a 'pure' function: a lambda is followed only in a verified body's statements (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:414:14: error [unsupported-semantics]: verified function 'std_algorithm' has a body this implementation cannot state as a value: it uses 'std::count_if' at line 419, a standard algorithm (SPEC.md STDOBL-043), which this implementation does not model" \
    "lambda_refusals.cpp:422:14: error [unsupported-semantics]: verified function 'std_function' has a body this implementation cannot state as a value: it uses 'std::function' at line 426, a type-erased callable (SPEC.md STDOBL-027), which this implementation does not model" \
    "lambda_refusals.cpp:433:14: error [unsupported-semantics]: verified function 'copied_and_aliased' has a body this implementation cannot state as a value: the lambda at line 438 captures 'pair' by copy and names the variable itself through a reference or a structured binding, which is not modeled (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:445:22: error [unsupported-semantics]: verified function 'copied_container' has a body this implementation cannot state as a value: the lambda at line 451 captures 'cells' by copy, of type '" \
    "lambda_refusals.cpp:458:14: error [unsupported-semantics]: verified function 'copied_and_bound' has a body this implementation cannot state as a value: the lambda at line 462 captures 'pair' by copy and names the variable itself through a reference or a structured binding, which is not modeled (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:470:19: error [unsupported-semantics]: verified function 'reached_by_inner_capture' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" \
    "lambda_refusals.cpp:486:19: error [unsupported-semantics]: verified function 'reached_by_own_reference' has a body this implementation cannot state as a value: a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)" \
    "lambda_refusals.cpp:498:19: error [unsupported-semantics]: verified function 'unmodeled_result' has a body this implementation cannot state as a value: the lambda at line 501 returns 'long double'; a lambda is modeled where it returns an integer, 'bool', an enumeration, an object tracked member by member or nothing (SPEC.md CONSTRUCT-078)" \
    "lambda_refusals.cpp:408:24: error [unsupported-semantics]: verified function 'pure_lambda' cannot be stated to the formal core: 'identity' is not available to the formal core as a definition" \
    "lambda_refusals.cpp:408:24: note: 'identity' was not admitted because a lambda's call operator is not modeled in a contract clause or in the definition of a 'pure' function: a lambda is followed only in a verified body's statements (SPEC.md CONSTRUCT-078)"

# refuse_claims <unit> <function>...: each function's claim is refused as false,
# none for a form the implementation does not model.
refuse_claims() {
    local name="$1"
    shift
    local status=0 function
    (cd "$FIXTURES" && "$CPPL" "-std=${STANDARD:-c++20}" --cppl-trust-report "$name.cpp" -o "$run/$name") \
        > "$run/$name.log" 2>&1 || status=$?
    if [ "$status" -ne 1 ] || [ -e "$run/$name" ]; then
        echo "$name ended with status $status, not a refusal" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if grep 'error \[' "$run/$name.log" | { grep -qvE 'error \[(kernel-rejection|proof-failure)\]' && cat > /dev/null; }; then
        echo "$name was refused for something other than its claims" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    for function in "$@"; do
        if ! grep -qE "error \[(kernel-rejection|proof-failure)\]: .*'$function[ ']" "$run/$name.log"; then
            echo "the claim of $function in $name was not refused" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

# SPEC: CONSTRUCT-078, EXPR-029, LOOP-005
# The twins of `fixtures/lambda_statements.cpp`: one call's loop taken for
# another's, an invariant that does not hold where a later call enters the loop,
# a return or a `break` inside a loop or a `switch` passed over, and one call's
# array read by the next.
refuse_claims lambda_statement_claims looped_twice written_through_capture written_through_parameter \
    returned_inside_loop broken_around_call switched switched_around_call kept_apart generic_loop

# SPEC: CONSTRUCT-078, EXPR-029, 12.9
# The twins of `fixtures/lambda_objects.cpp`: a copy claimed to see a later
# write of the object, a parameter by value claimed to be the caller's object
# and one by reference claimed not to, and a returned object's members confused.
refuse_claims lambda_object_claims copied_before_write copied_by_default copied_at_call initialized_objects \
    copy_beside_original copied_before_loop passed_by_value passed_list written_by_reference \
    assigned_by_reference read_by_reference returned_object returned_copy

# SPEC: CONSTRUCT-078, EXPR-029, 12.9, CONTRACT-009
# The twins of `fixtures/lambda_captures.cpp`: a write through a reference an
# init-capture declares claimed not to reach what it is bound to, or to reach a
# copy of it, a copy of `*this` claimed to see a later write of the object, and
# a pack captured claimed to hold more than its elements.
refuse_claims lambda_capture_claims bound_by_name bound_to_parameter bound_members bound_object copied_and_bound \
    bound_before_loop bound_in_loop Meter::copied_then_written Meter::replaced Meter::called_on_copy copied_pack \
    referenced_pack initialized_pack bound_pack

echo 'false lambda claims and unmodeled lambda forms refused'
