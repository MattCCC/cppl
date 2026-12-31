#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/disjunction.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/disjunction.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Laws proven: +9$' "$run/report"
    grep -Eq '^  by a written proof: +1$' "$run/report"
    grep -Eq '^Proof declarations proven: +1$' "$run/report"
    grep -Eq '^Function contracts proven: +2$' "$run/report"
    grep -Eq '^Call preconditions proven: +1$' "$run/report"
    grep -Eq '^Laws trusted: +0$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    test "$("$run/program")" = '2 1'
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = '2 1'

    # SPEC: PROOFSRC-001, PROOFSRC-002, PROOFSRC-003, PROOFSRC-004, PROOF-007
    "$CPPL" "-std=$standard" "$FIXTURES/proposition_projections.cpp" -o "$run/projections" \
        --cppl-trust-report "--cppl-emit-projection=$run/projections.cpp" > "$run/report"
    grep -Eq '^Laws proven: +3$' "$run/report"
    grep -Eq '^Proof declarations proven: +9$' "$run/report"
    grep -Eq '^Laws trusted: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    if grep -Eq 'split|guarded_direction|infer_right|projected_pair' "$run/projections.cpp"; then
        exit 1
    fi
    "$run/projections"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/projections.cpp" -o "$run/ordinary"
    "$run/ordinary"

    # SPEC: FORALL-001, PROOF-002, VERIFIED-014, ERASE-003.
    "$CPPL" "-std=$standard" "$FIXTURES/guarded_choices.cpp" -o "$run/choices" \
        --cppl-trust-report "--cppl-emit-projection=$run/choices.cpp" > "$run/report"
    grep -Eq '^Laws proven: +7$' "$run/report"
    grep -Eq '^Function contracts proven: +1$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trust-dependent claims: +0$' "$run/report"
    grep -Eq '^Laws trusted: +0$' "$run/report"
    if grep -Eq '\b(law|forall|expects|ensures|verified|alternative|assert|__builtin_trap)\b' "$run/choices.cpp"; then
        exit 1
    fi
    "$run/choices"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/choices.cpp" -o "$run/choices-erased"
    "$run/choices-erased"

    # SPEC: EQ-007, PROOF-002, ERASE-003. The choice hidden in a
    # definition remains executable. All logical alternatives erase.
    "$CPPL" "-std=$standard" "$FIXTURES/conditional_alternatives.cpp" -o "$run/selected" \
        --cppl-trust-report "--cppl-emit-projection=$run/selected.cpp" > "$run/report"
    grep -Eq '^Laws proven: +13$' "$run/report"
    grep -Eq '^Function contracts proven: +1$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trust-dependent claims: +0$' "$run/report"
    if grep -Eq '\b(law|pure|forall|expects|ensures|verified|transported|assert|__builtin_trap)\b' "$run/selected.cpp"; then
        exit 1
    fi
    "$run/selected"
    # SPEC: PROOF-002. The comparisons a premise states are decided before an
    # equality derived from a selection is split, so the chain of selections
    # closes by linear arithmetic alone.
    "$CPPL" prove "-std=$standard" "$FIXTURES/conditional_alternatives.cpp" > "$run/methods"
    if ! grep -Eq "PROVEN law proposition 'chained' \[obligation [0-9a-f]+\]: linear-arithmetic\$" "$run/methods"; then
        echo "the law 'chained' is not closed by its comparisons alone ($standard)" >&2
        grep -F "'chained'" "$run/methods" >&2 || true
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/selected.cpp" -o "$run/native"
    "$run/native"
done

reject() {
    local name="$1"
    cat > "$run/$name.cpp"
    echo 'int main() { return 0; }' >> "$run/$name.cpp"
    if "$CPPL" -std=c++17 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "invalid disjunction accepted: $name" >&2
        exit 1
    fi
    test ! -e "$run/$name"
    if grep -q PROVEN "$run/$name.log"; then
        echo "invalid disjunction described as proven: $name" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    grep -q error "$run/$name.log"
}

# SPEC: EQ-007, PROOF-002, FORALL-001, ARITH-003.
reject changed_arm <<'CPP'
pure unsigned pick(unsigned a, unsigned b, unsigned c) { return a < b ? a : c; }
law bad(unsigned a, unsigned b, unsigned c)
    proves ((pick(a,b,c) == a && a < b) || (pick(a,b,c) == b && b <= a));
CPP
reject captured_offset <<'CPP'
pure unsigned pick(unsigned a, unsigned b) { return a < b ? a : b; }
law bad(unsigned a, unsigned b)
    proves (forall (unsigned a) { pick(a,b) + a == a + a || pick(a,b) + a == b + b });
CPP
reject wrapped_order <<'CPP'
pure unsigned pick(unsigned a, unsigned b) { return a < b ? a : b; }
law bad(unsigned a, unsigned b)
    proves (pick(a,b) + 1u > a || pick(a,b) + 1u > b);
CPP
for name in changed_arm captured_offset wrapped_order; do
    grep -q "error \\[kernel-rejection\\]: law 'bad' is not proven" "$run/$name.log"
done

# SPEC: FORALL-001, PROOF-002. Candidate values never justify their guards.
reject neither_guard <<'CPP'
law bad(unsigned a, unsigned b, unsigned c, unsigned x, unsigned y)
    expects (forall (unsigned k) { ((k == y && a == 0u) || (x + 1u == k && b == 0u)) ==> a <= c })
    proves (a <= c);
CPP
reject dependent_guard <<'CPP'
law bad(unsigned a, unsigned c, unsigned x)
    expects (forall (unsigned k) { k == x + 1u ==> forall (unsigned j) { (j == k + 1u && k < j) ==> a <= c } })
    proves (a <= c);
CPP
reject either_is_insufficient <<'CPP'
law bad(unsigned a, unsigned b, unsigned c, unsigned x)
    expects (forall (unsigned k) { k == x + 1u ==> ((a <= k && k <= c) || (a <= b && b <= c)) })
    proves (a <= b);
CPP
reject wrong_outer_scope <<'CPP'
law bad(unsigned a, unsigned b, unsigned c, unsigned x)
    expects (forall (unsigned k) { k == x + 1u ==> (a <= k && k <= b && b <= c) })
    proves (forall (unsigned i) { i <= b ==> i <= a });
CPP

# SPEC: PROOFSRC-003, PROOFSRC-004, PROOF-007
reject cannot_project_disjunct <<'CPP'
proof wrong(unsigned x) proves ((x == 0u || x == 1u) ==> x == 0u) {
    assume h : x == 0u || x == 1u;
    apply h;
}
CPP
reject projection_requires_premise <<'CPP'
law pair(unsigned x) expects (x < 2u) proves (x <= 1u && (x == 0u || x == 1u));
proof wrong(unsigned x) proves (x <= 1u) { apply pair(x); }
CPP
reject exact_requires_whole <<'CPP'
proof wrong(unsigned x) proves ((x == 0u && x < 5u) ==> x == 0u) {
    assume h : x == 0u && x < 5u;
    exact h;
}
CPP
reject one_way_only <<'CPP'
proof wrong(unsigned a, unsigned b) proves ((a == 0u ==> b == 1u) ==> b == 1u ==> a == 0u) {
    assume h : a == 0u ==> b == 1u;
    assume p : b == 1u;
    apply h;
    exact p;
}
CPP
reject undecided_inside_pair <<'CPP'
proof mixed(unsigned x) proves (((forall(unsigned y){ y == x ==> x == 0u }) && x < 6u) ==> x == 0u) {
    assume h : (forall(unsigned y){ y == x ==> x == 0u }) && x < 6u;
    apply h;
    refl;
}
CPP
grep -qF 'the goal does not decide argument 1' "$run/undecided_inside_pair.log"

# SPEC: PROOFSRC-004
# Neither side holds, so the disjunction does not.
reject no_side_holds <<'CPP'
law wrong(unsigned x) proves (x == 0u || x == 1u);
CPP

# A disjunction is not granted because one of its sides must be true. There is
# no excluded middle in this core, and none is assumed to close a goal.
# An unsigned value's cases come from induction, which a signed one has not.
reject excluded_middle <<'CPP'
law wrong(int x) proves (x == 0 || x != 0);
CPP
# Nor as a function's postcondition, whose sides state each comparison's truth:
# a split on the equality the goal spells does not close it.
reject excluded_middle_contract <<'CPP'
verified void wrong(int x) ensures (x == 0 || x != 0) {}
CPP

# Supposing a disjunction does not establish either of its sides.
reject side_from_a_premise <<'CPP'
law wrong(unsigned x) expects (x == 0u || x == 1u) proves (x == 0u);
CPP
reject right_side_from_a_premise <<'CPP'
law wrong(unsigned x) expects (x == 0u || x == 1u) proves (x == 1u);
CPP

# The conclusion has to follow from every side: here the second case fails.
reject one_case_fails <<'CPP'
law wrong(unsigned x) expects (x == 0u || x == 5u) proves (x <= 1u);
CPP

# A disjunctive precondition is not discharged by a call site that establishes
# neither side.
reject unproved_disjunctive_precondition <<'CPP'
verified unsigned f(unsigned x) expects (x == 1u || x == 2u) ensures (result != 0u) { return x; }
verified unsigned wrong(unsigned x) ensures (result == 0u) { return f(x) - f(x); }
CPP

# A false side of a contract's conclusion.
reject false_disjunctive_contract <<'CPP'
verified unsigned wrong(unsigned x) ensures (result == 1u || result == 2u) { return x; }
CPP

# Wrong evidence, and a written failure that does not fall back to automation.
reject wrong_evidence <<'CPP'
proof first(unsigned x) proves (Eq<unsigned>(x, x)) { refl; }
proof wrong(unsigned x) proves (Eq<unsigned>(x, x) || Eq<unsigned>(x, 1u)) { exact first(x); }
CPP
reject written_failure <<'CPP'
law valid(unsigned x) proves (x == x || x == 1u);
proof wrong(unsigned x) proves (valid(x)) { exact missing; }
CPP

# A binder a side quantifies over is not the law's parameter.
reject capture <<'CPP'
law wrong(unsigned x)
    expects (Eq<unsigned>(x, 0u))
    proves ((forall (unsigned x) { Eq<unsigned>(x, 0u) }) || Eq<unsigned>(x, 1u));
CPP

# Malformed operands, and a proposition where a value is required.
reject missing_side <<'CPP'
law wrong(unsigned x) proves (x == 0u ||);
CPP
reject wrong_type <<'CPP'
proof wrong(unsigned x) proves (Eq<unsigned>(x, x) || 7u) { refl; }
CPP
# As a returned value, `||` is the value C++ evaluates, here always true, so a
# contract that says it is `x` does not hold.
reject as_a_value <<'CPP'
verified bool wrong(unsigned x) ensures (result == x) { return x == x || x == x; }
CPP
# A condition is not a value position: `||` there is elaborated into the routes
# it selects between. The true route is the union of the two sides, so it
# establishes neither of them on its own.
reject as_a_condition_establishes_neither_side <<'CPP'
verified unsigned wrong(unsigned x) ensures (result == 0u) {
    if (x == 0u || x != 1u) return x;
    return 0u;
}
CPP
# A loop invariant states its disjunction as a specification does, so it holds
# on entry only where one of its sides does.
reject in_an_invariant <<'CPP'
verified unsigned wrong(unsigned x) ensures (result == x) {
    while (x != x) invariant (x == 0u || x == 1u) { }
    return x;
}
CPP
reject in_an_argument <<'CPP'
pure unsigned g(unsigned x) { return x; }
law wrong(unsigned x) proves (g(Eq<unsigned>(x, x) || Eq<unsigned>(x, 1u)) == x);
CPP

grep -q 'kernel-rejection' "$run/excluded_middle.log"
grep -q 'kernel-rejection' "$run/excluded_middle_contract.log"
grep -q 'kernel-rejection' "$run/side_from_a_premise.log"
grep -q 'kernel-rejection' "$run/one_case_fails.log"
grep -q 'does not satisfy its contract' "$run/as_a_value.log"
grep -q 'does not hold on entry' "$run/in_an_invariant.log"
grep -q 'nested or malformed formal syntax' "$run/in_an_argument.log"
grep -q 'no proof or assumed premise' "$run/written_failure.log"
