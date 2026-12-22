#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/rejected-calls.XXXXXX")
reject() {
    local name="$1" pattern="$2" source="$3"
    printf '%s\n' "$source" > "$run/$name.cpp"
    if "$CPPL" -std=c++17 -c "$run/$name.cpp" -o "$run/$name.o" \
        > "$run/$name.out" 2> "$run/$name.err"; then
        echo "accepted invalid call composition: $name" >&2
        exit 1
    fi
    test ! -e "$run/$name.o"
    if ! grep -Eq "$pattern" "$run/$name.err"; then
        tail -30 "$run/$name.err" >&2
        exit 1
    fi
}
# SPEC: CONTRACT-001, CONTRACT-007, COVERAGE-023, CORPUS-005, CORPUS-027
reject missing_precondition 'call-site precondition' \
    'verified unsigned g(unsigned x) expects (x == 0u) ensures (result == x) { return x; } verified unsigned f(unsigned x) ensures (result == x) { return g(x); }'
reject false_precondition 'call-site precondition' \
    'verified unsigned g(unsigned x) expects (x == 0u) ensures (result == x) { return x; } verified unsigned f() ensures (result == 1u) { return g(1u); }'
reject ignored_result 'call-site precondition' \
    'verified unsigned g(unsigned x) expects (x == 0u) ensures (result == x) { return x; } verified unsigned f(unsigned x) ensures (x == x) { return g(x); }'
reject outer_precondition 'call-site precondition' \
    'verified unsigned g(unsigned x) expects (x == 0u) ensures (result == 1u) { return x + 1u; } verified unsigned f(unsigned x) expects (x == 0u) ensures (result == 2u) { return g(g(x)); }'
reject weak_contract 'does not satisfy its contract' \
    'verified unsigned g(unsigned x) ensures (x == x) { return x; } verified unsigned f(unsigned x) ensures (result == x) { return g(x); }'
reject weak_pure_contract 'does not satisfy its contract' \
    'verified pure unsigned g(unsigned x) ensures (x == x) { return x; } verified unsigned f(unsigned x) ensures (result == x) { return g(x); }'
reject false_callee 'callee.*not proven' \
    'verified unsigned g(unsigned x) ensures (result == 0u) { return x; } verified unsigned f(unsigned x) ensures (x == x) { return g(x); }'
reject argument_capture 'call-site precondition' \
    'verified unsigned g(unsigned a, unsigned b) expects (a == b) ensures (result == a) { return a; } verified unsigned f(unsigned x, unsigned y) expects (x == 0u) ensures (result == x) { return g(x, y); }'
reject wrong_overload 'call-site precondition' \
    'verified unsigned g(unsigned x) expects (x == 0u) ensures (result == x) { return x; } verified int g(int x) ensures (result == x) { return x; } verified unsigned f() ensures (result == 1u) { return g(1u); }'
# SPEC: TERMINATION-007
# Recursion without a measure would suppose the contract it is proving.
reject recursion 'it calls itself and states no measure' \
    'verified unsigned f(unsigned x) ensures (result == x) { return f(x); }'
reject mutual_recursion 'which reaches it again, and it states no measure' \
    'unsigned g(unsigned); verified unsigned f(unsigned x) ensures (result == x) { return g(x); } verified unsigned g(unsigned x) ensures (result == x) { return f(x); }'
reject argument_effect 'does not satisfy' \
    'verified unsigned g(unsigned x) ensures (result == x) { return x; } verified unsigned f(unsigned x) ensures (result == x + 1u) { return g(x++); }'
reject future_summary 'call-site precondition' \
    'verified unsigned g(unsigned x) expects (x == 0u) ensures (result == 0u) { return x; } verified unsigned f(unsigned x) ensures (result == 0u) { return g(g(x)); }'

# blocked <name> <count> <callee>: in the refused case <name>, each of the
# <count> obligations composed after a call to <callee> whose precondition is
# unproven is refused for that reason, naming <callee>. That is the call
# composition's gate. Without it the refusals remain but name an obligation
# number instead, and the diagnostic is part of the gate's contract
# (docs/MUTATION_TESTING.md 5).
blocked() {
    local name="$1" count="$2" callee="$3" found
    found=$(grep -cE "note: the kernel did not accept the evidence: call-site precondition for '$callee' is not proven\$" \
        "$run/$name.err" || true)
    if [ "$found" -ne "$count" ] || grep -q 'cannot make progress' "$run/$name.err"; then
        cat "$run/$name.err" >&2
        echo "$name: $found obligations, not $count, are refused for the unproven precondition of $callee" >&2
        exit 1
    fi
}

# accept <name> <source>: the twin of a refused case, which differs from it only
# in establishing the precondition it left unproven, compiles.
accept() {
    local name="$1" source="$2"
    printf '%s\n' "$source" > "$run/$name.cpp"
    if ! "$CPPL" -std=c++17 -c "$run/$name.cpp" -o "$run/$name.o" > "$run/$name.out" 2> "$run/$name.err"; then
        tail -30 "$run/$name.err" >&2
        echo "refused valid call composition: $name" >&2
        exit 1
    fi
    test -s "$run/$name.o"
}

# The outer call's precondition and the contract both rest on the inner call's.
blocked future_summary 2 g
accept future_summary_twin \
    'verified unsigned g(unsigned x) expects (x == 0u) ensures (result == 0u) { return x; } verified unsigned f(unsigned x) expects (x == 0u) ensures (result == 0u) { return g(g(x)); }'
# Every stage above the innermost call names it, not the call being composed.
reject chained_summary 'call-site precondition' \
    'verified unsigned g(unsigned x) expects (x == 0u) ensures (result == 0u) { return x; } verified unsigned f(unsigned x) ensures (result == 0u) { return g(g(g(x))); }'
blocked chained_summary 3 g
accept chained_summary_twin \
    'verified unsigned g(unsigned x) expects (x == 0u) ensures (result == 0u) { return x; } verified unsigned f(unsigned x) expects (x == 0u) ensures (result == 0u) { return g(g(g(x))); }'
# A later argument's unproven call blocks the outer call, whose own refusal
# names the argument's callee, after an earlier argument's proven one.
reject later_argument 'call-site precondition' \
    'verified unsigned g(unsigned x) expects (x == 0u) ensures (result == 0u) { return x; } verified unsigned h(unsigned a, unsigned b) expects (a == b) ensures (result == a) { return a; } verified unsigned f(unsigned x) ensures (result == 0u) { return h(g(0u), g(x)); }'
blocked later_argument 2 g
accept later_argument_twin \
    'verified unsigned g(unsigned x) expects (x == 0u) ensures (result == 0u) { return x; } verified unsigned h(unsigned a, unsigned b) expects (a == b) ensures (result == a) { return a; } verified unsigned f(unsigned x) expects (x == 0u) ensures (result == 0u) { return h(g(0u), g(x)); }'
# x <= 7 does not give x < 7: arithmetic proves order consequences, never
# strengthenings.
reject ordering_strengthening 'does not satisfy its contract' \
    'verified unsigned g(unsigned x) expects (x <= 7u) ensures (result < 7u) { return x; }'
# SPEC: CONTRACTCOMP-005, VERIFIED-015, VERIFIED-025, VERIFIED-028.
# The two calls pass the same place. Each reads a different version.
take='verified unsigned take(unsigned& x) ensures (result == old(x) && x == 0u) { unsigned previous = x; x = 0u; return previous; }'
twice='unsigned x = 7u; unsigned first = take(x); unsigned second = take(x); return first - second;'
accept separate_results "$take verified unsigned f() ensures (result == 7u) { $twice }"
reject conflated_results 'does not satisfy its contract' \
    "$take verified unsigned f() ensures (result == 0u) { $twice }"

# SPEC: VERIFIED-047. Neither a wide index nor a call's required element
# count may be truncated to the held extent's width.
accept count_fits 'verified void f(unsigned* p) expects (writable(p, 2u)) { p[1ull] = 0u; }'
reject truncated_subscript 'bound|index' \
    'verified void f(unsigned* p) expects (writable(p, 2u)) { p[4294967297ull] = 0u; }'
reject truncated_capability 'call-site precondition|capability' \
    'verified void fill(unsigned* p) expects (writable(p, 4294967297ull)) { p[0u] = 0u; }
    verified void f(unsigned* p) expects (writable(p, 2u)) { fill(p); }'

# SPEC: VERIFIED-038, VERIFIED-046, DEFINEDBEHAVIOR-008, CONTRACTCOMP-004.
# An empty argument deactivates only its own guarded permission.
reject null_to_strict "calling 'g' requires 'writable'" \
    'verified void g(unsigned* p) expects (writable(p)) { *p = 1u; }
    verified void f() ensures (true) { g(nullptr); }'
reject null_to_sized "calling 'g' requires 'readable'" \
    'verified unsigned g(const unsigned* p) expects (readable(p, 1u)) ensures (result == result) { return p[0]; }
    verified unsigned f() ensures (result == result) { return g(nullptr); }'
reject other_missing "calling 'g' requires 'writable" \
    'verified void g(bool* p, bool* q) expects ((p == nullptr || writable(p)) && writable(q)) { *q = true; }
    verified void f(bool* q) ensures (true) { g(nullptr, q); }'
reject non_literal "calling 'g' requires 'writable" \
    'verified void g(bool* p) expects (p == nullptr || writable(p)) { if (p != nullptr) *p = true; }
    verified void f(bool* p) ensures (true) { g(p); }'
reject null_other_guard 'call-site precondition' \
    'verified void g(bool* p, unsigned n) expects ((p == nullptr || writable(p)) && n < 4u) {}
    verified void f() ensures (true) { g(nullptr, 4u); }'
reject null_postcondition 'does not satisfy its contract' \
    'verified unsigned g(const unsigned* p) expects (p == nullptr || readable(p)) ensures (p != nullptr || result == 0u) {
        if (p == nullptr) return 0u;
        return *p;
    }
    verified unsigned f() ensures (result == 1u) { return g(nullptr); }'
reject null_but_requires_non_null 'call-site precondition' \
    'verified void g(bool* p) expects (p != nullptr) {}
    verified void f() ensures (true) { g(nullptr); }'

# SPEC: CONTRACT-003, LOOP-001. A valid measure still belongs last.
reject late_ensures "'ensures' must precede 'decreases'" \
    'verified unsigned f(unsigned x) decreases (x) ensures (result == x) { return x; }'
reject late_expects "'expects' must precede 'decreases'" \
    'verified void f(unsigned x) decreases (x) expects (x > 0u) {}'
reject late_invariant "'invariant' must precede 'decreases'" \
    'verified unsigned f(unsigned n) ensures (result == n) { unsigned i = 0u; while (i < n) decreases(n-i) invariant(i <= n) { ++i; } return i; }'

# SPEC: CONTRACT-001, CONTRACT-002, VERIFIED-011, VERIFIED-014, VERIFIED-020,
# VERIFIED-024, VERIFIED-028, LOOP-002, LOOP-005, CORRECT-004.
cap='pure unsigned cap(unsigned x) { if (x <= 10u) return x; return 10u; }'
summarized="$cap verified unsigned limit(unsigned x) ensures (result == cap(x)) { return cap(x); }"
reject summary_too_weak 'call-site precondition' \
    "$summarized verified unsigned below(unsigned x) expects (x < 10u) ensures (result == x) { return x; }
    verified unsigned f(unsigned x) ensures (result <= 10u) { return below(limit(x)); }"
reject summary_wrong_arm 'does not satisfy its contract' \
    "$cap verified unsigned f(unsigned x, unsigned y) ensures (result <= 10u) { if (x == cap(y)) return 0u; return x; }"
reject summary_stale 'does not satisfy its contract' \
    "$summarized verified unsigned f(unsigned x) ensures (result <= 10u) { unsigned local = limit(x); if (local == 0u) local = 11u; return local; }"
reject summary_failed_callee 'not proven|does not satisfy its contract' \
    "$cap verified unsigned wrong(unsigned x) ensures (result == cap(x)) { return x; }
    verified unsigned f(unsigned x) ensures (result <= 10u) { return wrong(x); }"
reject summary_not_preserved 'loop invariant .* is not preserved by an iteration' \
    "$summarized verified unsigned f(unsigned x, unsigned n) ensures (result <= 10u) {
    unsigned value = limit(x); unsigned i = 0u;
    while (i < n) invariant (value == cap(x) && i <= n) { ++i; if (i == n) { value = 11u; continue; } value = limit(x); }
    return value; }"
reject summary_partial 'not total|termination|no .decreases.' \
    "$summarized verified unsigned spin(unsigned x) ensures (result == cap(x)) { while (x == 0u) {} return limit(x); }
    verified unsigned f(unsigned x) ensures (result <= 10u) decreases (x) { return spin(x); }"
# SPEC: FORALL-001, CONTRACT-001, CONTRACT-009, VERIFIED-014, VERIFIED-028.
# An equality suggests an argument. All remaining conditions must still hold.
reject quantified_guard 'does not satisfy its contract' \
    'verified unsigned f(unsigned a, unsigned b, unsigned c, unsigned x, bool enabled)
    expects (forall (unsigned k) { (k == x && enabled) ==> (a <= k && k <= b && b <= c) })
    ensures (result <= c) { return a; }'
reject quantified_self 'does not satisfy its contract' \
    'verified unsigned f(unsigned a, unsigned b, unsigned c)
    expects (forall (unsigned k) { k == k + 1u ==> (a <= k && k <= b && b <= c) })
    ensures (result <= c) { return a; }'
reject quantified_nested 'does not satisfy its contract' \
    'verified unsigned f(unsigned a, unsigned b, unsigned c, unsigned x, unsigned y)
    expects (forall (unsigned k) { k == x ==> (forall (unsigned j) { (y == j && k == j) ==> (a <= k && k <= b && b <= j && j <= c) }) })
    ensures (result <= c) { return a; }'
reject quantified_receiver 'does not satisfy its contract' \
    'struct S { unsigned a; unsigned b; unsigned c;
    verified void reset(unsigned x)
    ensures (forall (unsigned k) { k == x ==> (a <= k && k <= b && b <= c) })
    { a = x; b = x; c = x; }
    verified unsigned stale(unsigned x) ensures (result <= c)
    { reset(x); c = 0u; return a; } };'
reject quantified_call 'call-site precondition' \
    'verified unsigned smaller(unsigned a, unsigned c) expects (a < c) ensures (result <= c) { return a; }
    verified unsigned f(unsigned a, unsigned b, unsigned c, unsigned x)
    expects (forall (unsigned k) { k == x ==> (a <= k && k <= b && b <= c) })
    ensures (result <= c) { return smaller(a, c); }'
echo 'unproved preconditions, weak summaries, and cyclic dependencies fail closed'
