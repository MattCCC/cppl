#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/rejected-locals.XXXXXX")
reject() {
    local name="$1" pattern="$2" source="$3"
    printf '%s\n' "$source" > "$run/$name.cpp"
    if "$CPPL" -std=c++17 -c "$run/$name.cpp" -o "$run/$name.o" \
        > "$run/$name.out" 2> "$run/$name.err"; then
        echo "accepted invalid local reasoning: $name" >&2
        exit 1
    fi
    test ! -e "$run/$name.o"
    if ! grep -Eq "$pattern" "$run/$name.err"; then
        tail -30 "$run/$name.err" >&2
        exit 1
    fi
}
# SPEC: EDGECASE-004, ARITH-008, STORAGE-002
reject converted_follows 'does not satisfy its contract' \
    'verified long long bad() ensures (result == 9ll) {
        long x = 3l;
        const long long& copy = x;
        x = 9l;
        return copy;
    }'
reject qualified_copy 'does not satisfy its contract' \
    'using Word = unsigned;
    verified unsigned bad() ensures (result == 3u) {
        unsigned x = 3u;
        const Word& alias = x;
        x = 9u;
        return alias;
    }'
reject uninitialized_conversion 'read of an uninitialized local' \
    'verified long long bad() ensures (true) {
        unsigned x;
        const long long& copy = x;
        return copy;
    }'
# SPEC: VERIFIED-025, VERIFIED-027, COVERAGE-020
# The version a return observes is the one its path established, never an
# earlier or a sibling path's.
reject stale_version 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; y = 7u; return y; }'
reject stale_initializer 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == 1u) { unsigned y = 1u; y = x; return y; }'
reject branch_version 'return path.*does not satisfy' \
    'verified unsigned f(unsigned x, bool b) ensures (result == x) { unsigned y = x; if (b) y = 0u; return y; }'
reject false_arm_with_locals 'return path.*does not satisfy' \
    'verified unsigned f(bool b) ensures (result == 1u) { unsigned y = 1u; if (b) return y; y = 2u; return y; }'
reject sibling_arm_version 'return path.*does not satisfy' \
    'verified unsigned f(bool a, bool b) ensures (result <= 2u) { unsigned y = 0u; if (a) { if (b) y = 1u; else y = 2u; } else { y = 3u; } return y; }'
reject inner_arm_version 'return path.*does not satisfy' \
    'verified unsigned f(bool a, bool b) ensures (result <= 1u) { unsigned y = 0u; if (a) { y = 1u; if (b) y = 5u; } return y; }'
reject flag_polarity 'return path.*does not satisfy' \
    'verified unsigned f(unsigned x) ensures (result <= 10u) { bool small = x <= 10u; if (small) return 10u; return x; }'
# C++ puts a local in scope inside its own initializer.
reject self_initialization 'holds no modeled value' \
    'verified unsigned f(unsigned x) ensures (result == 0u) { unsigned y = y; return 0u; }'
# A local is not a way to move a call away from where the program makes it.
reject initializer_call_precondition 'call-site precondition' \
    'verified unsigned g(unsigned x) expects (x <= 10u) ensures (result == x) { return x; } verified unsigned f(unsigned x) ensures (result <= 10u) { unsigned y = g(x); if (x <= 10u) return y; return 10u; }'
reject assignment_call_precondition 'call-site precondition' \
    'verified unsigned g(unsigned x) expects (x <= 10u) ensures (result == x) { return x; } verified unsigned f(unsigned x) ensures (result <= 10u) { unsigned y = 0u; y = g(x); return 10u; }'
# Declarations outside the modeled subset.
# A local declared without an initializer is read only where its path has
# assigned it; the accepted case is `e2e/uninitialized_locals.sh`.
# SPEC: DEFINEDBEHAVIOR-010
reject uninitialized 'read of an uninitialized local' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y; if (x > 0u) y = x; return y; }'
# A refined local declared without an initializer holds no value, so it holds no
# evidence either. Its declared type must never stand in for the proof that its
# predicate holds, or a refinement could be obtained by declaring one: the read
# owes an assignment, and nothing assigned it.
# SPEC: REFINEOBL-002, COVERAGE-001
reject uninitialized_refined_local 'without an initializer' \
    'type Positive = int where (self > 0); verified int f() ensures (result > 0) { Positive p; return p; }'
reject static_local 'has static storage and is not a constant' \
    'verified unsigned f(unsigned x) ensures (result == x) { static unsigned y = 0u; return x; }'
# A thread-local local holds, where it is declared, whatever an earlier call
# on its thread left, not its initializer (SPEC.md E.20, CONSTRUCT-107).
reject thread_local_local 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { thread_local unsigned y = 0u; return x + y; }'
reject reference_local 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; unsigned& r = y; r = 0u; return y; }'
# SPEC: COVERAGE-048, EDGECASE-045
reject volatile_local 'not modeled' \
    'verified unsigned f(unsigned x) ensures (result == x) { volatile unsigned y = x; return y; }'
# A pointer to one local is followed to it, so a write through it is the
# local's; a pointer formed any other way is not modeled.
reject pointer_local 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; unsigned* p = &y; *p = 0u; return y; }'
reject pointer_to_pointer_local 'not modeled' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; unsigned* p = &y; unsigned** q = &p; return y; }'
reject null_pointer_local 'not modeled' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; unsigned* p = nullptr; return y; }'
# SPEC: ARITH-008, COVERAGE-007
# Initializing an int from an unsigned owes that the value fits, whether or not
# the local is read; assigning a wider unsigned reduces it, so the false
# contract is what fails.
reject narrowing_initializer 'unrepresentable conversion' \
    'verified unsigned f(unsigned x) ensures (result == x) { int y = x; return x; }'
reject narrowing_assignment 'does not satisfy its contract' \
    'verified unsigned f(unsigned x, unsigned long long z) ensures (result == x) { unsigned y = x; y = z; return y; }'
# An array local is tracked as one place per element (SPEC.md 12.10), so an
# element holds what its initializer put there and nothing more. A claim about
# one that its construction does not establish must still fail.
reject aggregate_element_is_not_unconstrained 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == 0u) { unsigned y[2] = {x, x}; return y[1]; }'
# A variable index names a symbolic element place: which element it selects is
# not decided, so the value read is the element its index selects and not any
# one initializer (RFC 0014 §4, §17 step 7, SPEC.md STORAGE-010).
reject variable_index_names_no_decided_element 'does not satisfy its contract' \
    'verified unsigned f(unsigned x, unsigned i) expects (i < 2u) ensures (result == x) { unsigned y[2] = {x, x + 1u}; return y[i]; }'
# An empty braced list is its type's zero, not any other value.
reject empty_braces 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) expects (x < 100u) ensures (result == x + 1u) { unsigned y{}; return y + x; }'
reject typedef_declaration 'only variable declarations' \
    'verified unsigned f(unsigned x) ensures (result == x) { typedef unsigned number; return x; }'
# SPEC: VERIFIED-026
# Mutations outside the closed local model.
# An update is the assignment it abbreviates, and is refused wherever that
# assignment would be.
reject wrong_increment 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; ++y; return y; }'
reject wrong_compound 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; y -= 1u; return y + 2u; }'
reject bitwise_update 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; y &= 1u; return y; }'
reject shift_update 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; y <<= 1u; return y; }'
reject signed_increment 'signed type' \
    'verified int f(int x) ensures (result == x) { int y = x; ++y; return x; }'
reject signed_compound 'signed type' \
    'verified int f(int x) ensures (result == x) { int y = x; y += 1; return x; }'
reject narrow_increment 'does not satisfy its contract' \
    'verified unsigned f(unsigned char x) ensures (result == x) { unsigned char y = x; ++y; return y; }'
# The addition is computed in `long long` and its value converted back to
# `unsigned` (ARITH-013), so the local no longer holds what it was given.
reject converted_update 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; y += 1LL; return y; }'
reject parameter_increment 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { x++; return x; }'
reject update_in_value 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; unsigned z = ++y; return z; }'
reject negation_statement 'only if/else' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; -y; return y; }'
reject parameter_assignment 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { x = 0u; return x; }'
reject chained_assignment 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == 0u) { unsigned y = 0u, z = 0u; y = z = x; return z; }'
reject assignment_in_guard 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == 0u) { unsigned y = 0u; if ((y = x) == 0u) return y + 1u; return 0u; }'
# A statement-level comma runs both operands, in order (C++ [expr.comma]).
reject comma_assignments 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == 1u) { unsigned y = 0u; y = 1u, y = 2u; return y; }'
reject forwarding_reference 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; auto&& r = y; r = 0u; return y; }'
reject lambda_capture 'does not satisfy its contract' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; auto g = [&] { y = 0u; }; g(); return y; }'
reject structured_binding 'does not satisfy its contract' \
    'struct P { unsigned a, b; }; verified unsigned f(unsigned x) ensures (result == x) { P p{x, x}; auto& [a, b] = p; a = 0u; return p.a; }'
reject global_assignment 'has static storage and is not a constant' \
    'unsigned g = 0u; verified unsigned f(unsigned x) ensures (result == x) { g = x; return x; }'
reject global_read 'has static storage and is not a constant' \
    'unsigned g = 0u; verified unsigned f(unsigned x) ensures (result == x) { unsigned y = g; return x; }'
# Every read repeats its local's value; a doubling chain is refused, not expanded.
chain='unsigned y0 = x;'
for i in $(seq 1 40); do chain="$chain unsigned y$i = y$((i - 1)) + y$((i - 1));"; done
reject exponential_expansion 'expands to more than' \
    "verified unsigned f(unsigned x) ensures (result == x) { $chain if (y40 == 0u) return x; return x; }"
reject sequenced_value 'does not establish that' \
    'verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; unsigned z = y++ + y; return z; }'
# A value is evaluated where the local is written, read or not.
reject unread_signed_overflow 'signed type' \
    'verified int f(int x) ensures (result == x) { int y = x + 1; return x; }'
reject unread_signed_assignment 'signed type' \
    'verified int f(int x, bool b) ensures (result == x) { int y = x; if (b) y = y * 2; return x; }'
reject call_effect 'not declared pure' \
    'unsigned effect(); verified unsigned f(unsigned x) ensures (result == x) { unsigned y = effect(); return x; }'
reject out_of_scope 'undeclared identifier|not a parameter or local' \
    'verified unsigned f(unsigned x) ensures (result == x) { if (x == 0u) { unsigned y = x; } return y; }'
# SPEC: PURE-001, PURE-002, PURE-005, ARITH-011, EQ-002, EQ-007.
# The direct copy is proven in pure_local_definitions.cpp.
reject pure_local 'is not proven' \
    'pure unsigned g(unsigned x) { unsigned y = x; y = 0u; return y; } law l(unsigned x) proves (g(x) == x);'
reject pure_local_wrap 'is not proven' \
    'pure unsigned g(unsigned x) { unsigned y = x + 1u; return y; } law l(unsigned x) proves (g(x) > x);'
reject pure_unread_overflow 'signed overflow' \
    'pure int g(int x) { int y = x + 1; return x; } law l(int x) proves (g(x) == x);'
reject pure_nonlocal 'not available|not admitted' \
    'unsigned hidden = 0u; pure unsigned g(unsigned x) { unsigned y = x; hidden = x; return y; } law l(unsigned x) proves (g(x) == x);'
reject pure_guarded_local 'preconditions only a verified caller owes' \
    'verified pure unsigned only_zero(unsigned x) expects (x == 0u) ensures (result == x) { return x; } pure unsigned g(unsigned x) { unsigned y = only_zero(x); return y; } law l(unsigned x) proves (g(x) == x);'
reject pure_expansion 'expands to more than' \
    "pure unsigned g(unsigned x) { $chain return y40; } law l(unsigned x) proves (g(x) == x);"
echo 'stale versions, moved calls, and unsupported declarations fail closed'
