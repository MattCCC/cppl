#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/rejected-paths.XXXXXX")
reject() {
    local name="$1" pattern="$2" source="$3"
    printf '%s\n' "$source" > "$run/$name.cpp"
    if "$CPPL" -std=c++17 -c "$run/$name.cpp" -o "$run/$name.o" \
        > "$run/$name.out" 2> "$run/$name.err"; then
        echo "accepted invalid path verification: $name" >&2
        exit 1
    fi
    test ! -e "$run/$name.o"
    if ! grep -Eq "$pattern" "$run/$name.err"; then
        tail -30 "$run/$name.err" >&2
        exit 1
    fi
}
# SPEC: VERIFIED-019, VERIFIED-022
reject false_else 'return path.*does not satisfy' \
    'verified unsigned f(unsigned x) ensures (result <= 10u) { if (x <= 10u) return x; else return 11u; }'
reject false_then 'return path.*does not satisfy' \
    'verified unsigned f(unsigned x) ensures (result <= 10u) { if (x <= 10u) return 11u; return 10u; }'
reject wrong_subject 'return path.*does not satisfy' \
    'verified unsigned f(unsigned x, unsigned y) ensures (result <= 10u) { if (x <= 10u) return y; return 10u; }'
reject wrong_polarity 'return path.*does not satisfy' \
    'verified unsigned f(unsigned x) ensures (result <= 10u) { if (x <= 10u) return 10u; return x; }'
# Arithmetic proves what follows from a guard, never more than follows.
reject order_strengthening "return path 'f path 1'" \
    'verified unsigned f(unsigned x) ensures (result < 10u) { if (x <= 10u) return x; return 0u; }'
reject order_narrowing "return path 'f path 1'" \
    'verified unsigned f(unsigned x) ensures (result < 5u) { if (x < 20u) return x; return 0u; }'
reject false_reassociation 'does not satisfy its contract' \
    'verified unsigned f(unsigned x, unsigned y, unsigned z) ensures (result == (x + y) * z) { return x + y * z; }'
# Unsigned arithmetic wraps, and the kernel knows it.
reject wrapping_subtraction 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result < x) { return x - 1u; }'
reject wrapping_increment 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result > x) { return x + 1u; }'
reject wrapping_product 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result >= x) { return x * 2u; }'
# SPEC: ARITH-006, ARITH-007, DEFINEDBEHAVIOR-001, DEFINEDBEHAVIOR-002
# A signed operation owes representability on the path that evaluates it, and a
# division a nonzero divisor; the path's guard is all it may use.
reject signed_subtraction 'signed overflow' \
    'verified int f(int x) ensures (result <= 10) { return x - 1; }'
reject signed_product 'signed overflow' \
    'verified int f(int x) ensures (result == 2 * x) { return x * 2; }'
reject division 'division by zero' \
    'verified unsigned f(unsigned x, unsigned y) ensures (result <= x) { return x / y; }'
reject signed_add 'signed overflow' \
    'verified int f(int x) ensures (result >= 10) { if (x < 10) return 10; return x + 1; }'
reject missing_return 'every path must return' \
    'verified unsigned f(unsigned x) ensures (result <= 10u) { if (x <= 10u) return x; }'
reject effect_guard 'does not satisfy' \
    'verified unsigned f(unsigned x) ensures (result < 10u) { if (++x <= 10u) return x; return 0u; }'
reject effect_arm 'return path.*does not satisfy' \
    'verified unsigned f(unsigned x) ensures (result <= 10u) { if (x <= 10u) { x = 11u; return x; } return 10u; }'
reject conversion 'does not satisfy' \
    'verified unsigned f(unsigned x, bool b) ensures (result == 0u) { if (x <= b) return x; return 0u; }'
reject float_comparison 'not modeled' \
    'verified unsigned f(float x) ensures (result <= 10u) { if (x <= 10.0f) return 0u; return 10u; }'
# `&&` in a condition is elaborated into the routes it selects between, so the
# route where it fails is the union of `x > 10` and `x <= 10 && x == 0`, not a
# single route supposing both sides false. Returning `x` there is not justified.
reject short_circuit_false_route 'return path.*does not satisfy' \
    'verified unsigned f(unsigned x) ensures (result <= 10u) { if (x <= 10u && x != 0u) return 0u; return x; }'
# A switch is modeled (negative/switch_statements.sh): each case is a path.
reject switch_statement 'return path.*does not satisfy' \
    'verified unsigned f(unsigned x) ensures (result == 10u) { switch (x) { case 0: return 0u; default: return 10u; } }'
# An init-statement runs first and its declaration is the same value in the
# condition and the branches (C++ [stmt.if]): at 10 this returns 10.
reject if_initializer 'return path.*does not satisfy' \
    'verified unsigned f(unsigned x) ensures (result < 10u) { if (unsigned y = x; y <= 10u) return y; return 10u; }'
# libclang lists the init-statement first, where the condition otherwise stands,
# and it was once read as the condition: this claim held only under that reading.
# Its accepted twin, `init_then_call`, is in fixtures/if_statements.cpp.
reject if_initializer_read_as_condition 'does not satisfy its contract' \
    'verified bool above(unsigned x) ensures (true) { return x > 3u; } verified unsigned f(unsigned x) ensures (result == 7u) { unsigned y = 1u; if (y = 7u; above(x)) { y = 0u; } return y; }'
reject branch_call_precondition 'call-site precondition' \
    'verified unsigned g(unsigned x) expects (x <= 10u) ensures (result <= 10u) { return x; } verified unsigned f(unsigned x) ensures (result <= 10u) { if (x <= 10u) return 10u; else return g(x); }'
reject future_guard 'call-site precondition' \
    'verified unsigned g(unsigned x) expects (x <= 10u) ensures (result == x) { return x; } verified unsigned f(unsigned x) ensures (result <= 10u) { if (g(x) <= 10u) return x; return 10u; }'
reject boolean_false_arm 'return path.*does not satisfy' \
    'verified unsigned f(bool b) ensures (result == 1u) { if (b) return 1u; return 2u; }'
reject sibling_hypothesis 'return path.*does not satisfy' \
    'verified unsigned f(unsigned x, unsigned y) ensures (result <= 10u) { if (x <= 10u) { if (y <= 10u) return x; return y; } return 10u; }'
# A path that can be reached is not mistaken for one that cannot: x <= 10 and
# x >= 10 leave x == 10, where 11 <= 10 is false.
reject consistent_inner_path "return path 'f path 1'" \
    'verified unsigned f(unsigned x) ensures (result <= 10u) { if (x <= 10u) { if (x >= 10u) return 11u; return x; } return 10u; }'
reject sibling_summary 'return path.*does not satisfy' \
    'verified unsigned g(unsigned x) ensures (result == 0u) { return 0u; } verified unsigned f(unsigned x) ensures (result == 0u) { if (x == 0u) return g(x); return x; }'
reject failed_callee_path 'callee.*not proven' \
    'verified unsigned g(unsigned x) ensures (result <= 10u) { if (x <= 10u) return x; return 11u; } verified unsigned f(unsigned x) ensures (result <= 10u) { return g(x); }'
# SPEC: PURE-005, PURE-007, EQ-001, EQ-004, EQ-005. The corresponding
# non-strict bound is proven in pure_local_definitions.cpp.
reject pure_branch 'is not proven' \
    'pure unsigned g(unsigned x) { if (x <= 10u) return x; return 10u; } law l(unsigned x) proves (g(x) < 10u);'
reject pure_wrong_order 'is not proven' \
    'pure unsigned g(unsigned x) { if (x <= 10u) return 10u; return x; } law l(unsigned x) proves (g(x) <= 10u);'
reject pure_unknown_branch 'is not proven|reflexivity' \
    'pure unsigned g(unsigned x) { if (x == 0u) return 1u; return 0u; } law l(unsigned x) proves (g(x) == 0u) { refl; }'
reject pure_input_not_constant 'is not proven' \
    'pure unsigned g(unsigned x) { if (x == 0u) return 1u; return x; } law l(unsigned x) proves (1u == g(x));'
reject pure_undefined_branch 'division by zero|only under a condition' \
    'pure unsigned g(unsigned x) { if (x == 0u) return 1u / x; return x; } law l() proves (g(3u) == 3u);'
reject pure_recursive_branch 'recursive' \
    'pure unsigned g(unsigned x) { if (x == 0u) return x; return g(x); } law l() proves (g(0u) == 0u);'
reject recursive_branch 'recursive|not available' \
    'verified unsigned f(unsigned x) ensures (result <= 10u) { if (x <= 10u) return x; return f(x); }'
# SPEC: VERIFIED-020
# A guard holds only inside its arm. Each case below is rejected at the one
# path whose goal is false, so the rejection is the leak and not an
# incompleteness elsewhere in the body.
reject join_leak "return path 'f path 2'" \
    'verified unsigned f(unsigned x) ensures (result <= 10u) { if (x <= 10u) {} return x; }'
reject nested_join_leak "return path 'f path 2'" \
    'verified unsigned f(unsigned x, unsigned y) ensures (result <= 10u) { if (x <= 10u) { if (y <= 10u) {} } return y; }'
reject else_if_tail "return path 'f path 3'" \
    'verified unsigned f(unsigned x) ensures (result <= 10u) { if (x <= 10u) return x; else if (x <= 20u) return 10u; return 11u; }'
reject double_negation "return path 'f path 1'" \
    'verified unsigned f(unsigned x) ensures (result <= 10u) { if (!!(x <= 10u)) return 11u; return 0u; }'
# A call in a guard is evaluated before its guard holds, whatever the polarity.
reject negated_guard_call 'call-site precondition' \
    'verified unsigned g(unsigned x) expects (x <= 10u) ensures (result == x) { return x; } verified unsigned f(unsigned x) ensures (result <= 10u) { if (!(g(x) <= 10u)) return 10u; return 0u; }'
reject call_in_false_arm 'call-site precondition' \
    'verified unsigned g(unsigned x) expects (x == 0u) ensures (result == 0u) { return x; } verified unsigned f(unsigned x) ensures (result == 0u) { if (x == 0u) return 0u; return g(x); }'
echo 'false paths, leaked evidence, unreachable paths, and unsupported semantics fail closed'
