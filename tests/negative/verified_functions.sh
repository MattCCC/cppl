#!/usr/bin/env bash
set -euo pipefail

CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/rejected-contracts.XXXXXX")

reject() {
    local name="$1" pattern="$2" source="$3"
    printf '%s\n' "$source" > "$run/$name.cpp"
    if "$CPPL" -std=c++17 -c "$run/$name.cpp" -o "$run/$name.o" \
        --cppl-trust-report > "$run/$name.report" 2> "$run/$name.err"; then
        echo "accepted unsupported or false contract: $name" >&2
        exit 1
    fi
    test ! -e "$run/$name.o"
    grep -Eq "$pattern" "$run/$name.err"
}

# SPEC: VERIFIED-001, VERIFIED-008, CONTRACT-002, CORPUS-004, DECLCOVER-016
reject wrong_body 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { return 0u; }'
reject unused_result 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (x == 0u) { return x; }'
reject wrong_premise 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) expects (x == 1u) ensures (result == 0u) { return x; }'
# SPEC: VERIFIED-009
reject parameter_capture 'does not satisfy its contract' \
    'verified unsigned f(unsigned x, unsigned y) ensures (result == x) { return y; }'
reject bad_rewrite 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) expects (x == 0u) ensures (result == 2u) { return x + 1u; }'
reject branch 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { if (x == 0u) return 1u; else return x; }'
reject loop_condition_conversion 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == 1u) { while (x) { x = x - 1u; } return x; }'
# A backward `goto` forms a loop with no invariant (a forward one is modeled:
# negative/goto_statements.sh).
reject goto_statement "a 'goto' to 'again', a label before it, forms a loop that states no invariant" \
    'verified unsigned f(unsigned x) ensures (result == x) { again: if (x == 0u) goto again; return x; }'
reject multiple_returns 'unreachable trailing' \
    'verified unsigned f(unsigned x) ensures (result == x) { return x; return x; }'
reject mutation 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { return ++x; }'
# SPEC: ADMISSIBLE-002
reject reference_false_post_state 'does not satisfy its contract' \
    'verified unsigned f(unsigned& x) ensures (result == x) { unsigned before = x; x = 0u; return before; }'
reject throwing 'no path of this body returns normally' \
    'verified unsigned f(unsigned x) ensures (result == x) { throw x; }'
# SPEC: CALL-001, BOUNDARY-001
reject impure_call 'not available|not declared pure' \
    'unsigned g(unsigned x) { return x; } verified unsigned f(unsigned x) ensures (result == x) { return g(x); }'
reject signed_overflow 'signed overflow' \
    'verified int f(int x) ensures (result == x + 1) { return x + 1; }'
# SPEC: ARITH-008
# An int returned as unsigned is reduced modulo 2^32: the conversion is modeled,
# so what fails is the false contract, not the conversion.
reject conversion 'does not satisfy its contract' \
    'verified unsigned f(int x) ensures (result == 0u) { return x; }'
reject global_read 'has static storage and is not a constant' \
    'unsigned g = 0u; verified unsigned f(unsigned x) ensures (result == x) { return g; }'
reject no_contract 'states no contract' \
    'verified unsigned f(unsigned x) { return x; }'
reject no_ensures 'ensures clause' \
    'verified unsigned f(unsigned x) expects (x == 0u) { return x; }'
# SPEC: CONTRACT-024. Each `ensures` clause is owed, whichever comes first.
reject first_ensures_unestablished 'to prove: x == 0 && x == x' \
    'verified unsigned f(unsigned x) ensures (result == 0u) ensures (result == x) { return x; }'
reject second_ensures_unestablished 'to prove: x == x && x == 0' \
    'verified unsigned f(unsigned x) ensures (result == x) ensures (result == 0u) { return x; }'
reject second_expects_needed 'does not satisfy its contract' \
    'verified unsigned f(unsigned x, unsigned y) expects (x == 1u && y == 2u) ensures (result == 4u) { return x + y; }'
reject first_expects_unestablished 'call.site precondition' \
    'verified unsigned g(unsigned x, unsigned y) expects (x == 1u && y == 2u) ensures (result == 3u) { return x + y; } verified unsigned f(unsigned y) expects (y == 2u) ensures (result == 3u) { return g(y, y); }'
reject second_expects_unestablished 'call.site precondition' \
    'verified unsigned g(unsigned x, unsigned y) expects (x == 1u && y == 2u) ensures (result == 3u) { return x + y; } verified unsigned f(unsigned x) expects (x == 1u) ensures (result == 3u) { return g(x, x); }'
# Clang's own error, reported rather than crashing on its recovery expressions.
reject malformed_law_proposition 'error \[cpp-semantic\]' \
    'law l(unsigned x) proves (exists(unsigned y) y == x);'
reject malformed_contract 'error \[cpp-semantic\]' \
    'verified unsigned f(unsigned x) ensures (foo(unsigned y) y == x) { return x; }'
reject declaration_only 'not defined in this translation unit' \
    'verified unsigned f(unsigned x) ensures (result == x);'
# SPEC: ADMISSIBLE-012
reject runtime_result 'undeclared identifier.*result' \
    'verified unsigned f(unsigned x) ensures (result == x) { return result; }'
reject result_in_expects 'undeclared identifier.*result' \
    'verified unsigned f(unsigned x) expects (result == 0u) ensures (result == x) { return x; }'
# A member function of a class at namespace scope is verified with its
# implicit object (e2e/verified_methods.sh); one of a class local to a function
# body is refused, as every other declaration in a block is (SPEC.md CLASS-008).
reject local_class_method 'outside namespace scope' \
    'unsigned g() { struct S { verified unsigned f(unsigned x) ensures (result == x) { return x; } }; return 0u; }'
# SPEC: PURE-007
reject recursive 'it calls itself and states no measure' \
    'verified pure unsigned f(unsigned x) ensures (result == x) { return f(x); }'
# SPEC: CONTRACTCOMP-010
reject conditional_call 'call.site precondition' \
    'verified pure unsigned g(unsigned x) expects (x == 0u) ensures (result == 0u) { return x; } verified unsigned f(unsigned x) ensures (result == x) { return g(x); }'
reject unused_result_effect 'not declared pure' \
    'unsigned g(unsigned x) { return x; } verified unsigned f(unsigned x) ensures (x == x) { return g(x); }'
reject unused_result_overflow 'signed overflow' \
    'verified int f(int x) ensures (x == x) { return x + 1; }'
reject refl_cannot_rewrite 'does not establish law' \
    'law l(unsigned x) expects (x == 0u) proves (x + 1u == 1u); proof p(unsigned x) proves (l(x)) { refl; }'
reject bool_promotion 'does not satisfy' \
    'verified unsigned f(bool b) ensures (result == 1u) { if (b == true) return 0u; return 0u; }'
reject bool_widening 'does not satisfy' \
    'verified unsigned f(bool b) ensures (result == 0u) { return b; }'
reject volatile_parameter 'not modeled' \
    'verified unsigned f(volatile unsigned x) ensures (result == 0u) { return x; }'
# SPEC: PURE-001, PURE-002
reject false_pure_helper 'not admitted|not available' \
    'unsigned state = 0u; pure unsigned g(unsigned x) { return state; } verified unsigned f(unsigned x) ensures (x == x) { return g(x); }'
reject conditional_helper 'not admitted|not available' \
    'verified pure unsigned g(unsigned x) expects (x == 0u) ensures (result == 0u) { return x; } pure unsigned h(unsigned x) { return g(x); } verified unsigned f(unsigned x) ensures (result == x) { return h(x); }'
reject result_parameter 'redefinition of parameter.*result' \
    'verified unsigned f(unsigned result) ensures (result == 0u) { return result; }'

# A modeled operator is refused for what it is claimed to compute: no value is
# its own complement (SPEC.md CONSTRUCT-021).
reject bitwise_not 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { return ~x; }'
reject conditional_operator_false 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { return x == 0u ? 1u : x; }'
# A cast between integer types is the conversion it names (ARITH-008); a cast to
# `bool` converts by truth, which is not modeled.
reject explicit_cast 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { return (unsigned)(bool)x; }'
# A switch is modeled (negative/switch_statements.sh): what it returns is checked.
reject switch_statement 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == 0u) { switch (x) { default: return x; } }'
# A handler is modeled (negative/exception_handlers.sh): what it returns is checked.
reject try_block 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { try { if (x > 3u) throw 1; return x; } catch (...) { return x + 1u; } }'
reject discarded_call 'not declared pure' \
    'unsigned h(unsigned x); verified unsigned f(unsigned x) ensures (result == x) { h(x); return x; }'
# SPEC: TERMINATION-007
reject direct_recursion 'it calls itself and states no measure' \
    'verified unsigned f(unsigned x) ensures (result == x) { if (x == 0u) return 0u; return f(x - 1u) + 1u; }'
reject mutual_recursion "it calls 'g', which reaches it again, and it states no measure" \
    'unsigned g(unsigned); verified unsigned f(unsigned x) ensures (result == x) { return g(x); } verified unsigned g(unsigned x) ensures (result == x) { return f(x); }'
# A contract on a template is parameterized by the template's own parameters and
# states a claim interpreted per specialization, after substitution (SPEC.md 42
# TEMPLATE-001, Annex G.1). A template nothing instantiates therefore has no
# specialization to check: there is no obligation, and equally nothing proven.
# Reporting it as a verified function would claim a result no specialization
# established, so it is refused by name.
# SPEC: TEMPLATE-001, TEMPLATE-003
reject uninstantiated_function_template 'is not instantiated in this translation unit' \
    'template <typename T> verified T id(T x) ensures (result == x) { return x; }'
# The header is found past the specifiers that may stand between it and the
# `verified` keyword, so this is refused for the same stated reason.
reject specified_uninstantiated_template 'is not instantiated in this translation unit' \
    'template <typename T> inline verified T id(T x) ensures (result == x) { return x; }'
# SPEC: EXPR-029, CONSTRUCT-078
# A lambda's call is verified where it stands, its body lowered as Clang
# resolved the call (accepted twins: fixtures/lambdas.cpp). A claim past what
# the body computes is refused whichever route the lambda takes into the body:
# a named local holding one, and a call of one that never becomes a local. One
# written in a clause is refused by name: a clause is not a body. The capture
# case matters most: a by-reference capture writes the caller's refined local
# after its fact was established, so the write owes the refinement where the
# lambda's body makes it, or the report would claim a refinement the program
# does not maintain.
reject lambda_local 'does not satisfy its contract' \
    'verified int f(int x) expects (x > 0) ensures (result > x) { auto f = [](int v) { return v; }; return f(x); }'
reject lambda_reference_capture 'not shown to satisfy refinement type' \
    'type Positive = int where (self > 0); verified int f(int x) expects (x > 0) ensures (result > 0) { Positive p = x; auto clobber = [&p] { p = 0; }; clobber(); return p; }'
reject immediately_invoked_lambda 'does not satisfy its contract' \
    'verified int f(int x) expects (x > 0) ensures (result > x) { return [](int v) { return v; }(x); }'
reject lambda_in_clause "a lambda's call operator is not modeled" \
    'verified int f(int x) ensures ([](int v) { return v > 0; }(x)) { return x; }'

# SPEC: VERIFIED-002
# A contract is read whatever was reported before it. The earlier function's
# refused postcondition must not drop the later function's false contract
# unread: both failures are reported, each as its own.
FIXTURES="$2/negative"
status=0
"$CPPL" -std=c++17 -c "$FIXTURES/contract_after_an_unrelated_error.cpp" -o "$run/after_error.o" \
    > "$run/after_error.out" 2> "$run/after_error.err" || status=$?
test "$status" -ne 0
test ! -e "$run/after_error.o"
grep -q "the postcondition of verified function 'halves' is not modeled" "$run/after_error.err"
# And it is reported where the unmodeled expression was written.
grep -q "contract_after_an_unrelated_error.cpp:7:14: error" "$run/after_error.err"
grep -q "verified function 'claims_zero' does not satisfy its contract" "$run/after_error.err"

# SPEC: VERIFIED-018
# A call to a function that is neither pure nor verified is refused as such,
# even where it stands after a subscript's bound.
status=0
"$CPPL" -std=c++17 -c "$FIXTURES/impure_call_after_a_subscript.cpp" -o "$run/after_subscript.o" \
    > "$run/after_subscript.out" 2> "$run/after_subscript.err" || status=$?
test "$status" -ne 0
test ! -e "$run/after_subscript.o"
grep -q "it calls a function that is not declared pure" "$run/after_subscript.err"

# SPEC: DECLCOVER-021
# An attribute Clang compiles a function by as if a fact held asserts what no
# obligation states, on any redeclaration and in every spelling; the accepted
# twins are in fixtures/verified_functions.cpp.
for standard in c++17 c++20; do
    status=0
    "$CPPL" "-std=$standard" -c "$FIXTURES/asserting_attributes.cpp" -o "$run/attributes.o" \
        > "$run/attributes.out" 2> "$run/attributes.err" || status=$?
    test "$status" -ne 0
    test ! -e "$run/attributes.o"
    while IFS='|' read -r at attribute subject; do
        if ! grep -qF "asserting_attributes.cpp:$at: error [unsupported-semantics]: attribute '$attribute' on $subject asserts a fact the compiler assumes and nothing proves" \
            "$run/attributes.err"; then
            echo "attribute '$attribute' on $subject was not refused in $standard" >&2
            cat "$run/attributes.err" >&2
            exit 1
        fi
    done <<'ATTRIBUTES'
7:23|noreturn|verified function 'declared'
15:32|noreturn|verified function 'from_macro'
21:45|noreturn|verified function 'gnu_noreturn'
28:7|noreturn|verified function 'typed'
36:34|const|verified function 'constant'
46:19|pure|verified function 'local_pure'
52:19|nonnull|verified function 'parameter'
59:25|noreturn|verified function 'generic'
68:37|pure|verified function 'Cell::read'
80:28|const|the closure called here
ATTRIBUTES
    grep -qF "asserting_attributes.cpp:96:38: error [unsupported-semantics]: attribute 'cleanup' calls a function where the variable's scope ends, which is not modeled" \
        "$run/attributes.err"
done

echo 'false contracts and unsupported verified bodies fail closed'
