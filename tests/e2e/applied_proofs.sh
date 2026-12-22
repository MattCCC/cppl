#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/applied-proofs.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/applied_proofs.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Proof declarations proven: +9$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    test "$("$run/program")" = '3 7'
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = '3 7'

    # SPEC: LAW-001, LAW-003, FORALL-001, PROOF-003, PROOF-004, PROOF-005, PROOF-007, PROOF-016
    "$CPPL" "-std=$standard" "$FIXTURES/guarded_instantiation.cpp" -o "$run/guarded" \
        --cppl-trust-report "--cppl-emit-projection=$run/guarded.cpp" > "$run/report"
    grep -Eq '^Laws proven: +3$' "$run/report"
    grep -Eq '^Proof declarations proven: +10$' "$run/report"
    grep -Eq '^Function contracts proven: +1$' "$run/report"
    grep -Eq '^Impossible paths proven: +1$' "$run/report"
    grep -Eq '^Laws trusted: +0$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -qF 'return 999u;' "$run/guarded.cpp"
    if grep -Eq 'conditional_identity|everywhere|instantiate_after_premise|nested_steps' "$run/guarded.cpp"; then
        exit 1
    fi
    "$run/guarded"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/guarded.cpp" -o "$run/projected"
    "$run/projected"
done

reject() {
    local name="$1" expected="$2"
    cat > "$run/$name.cpp"
    echo 'int main() { return 0; }' >> "$run/$name.cpp"
    if "$CPPL" -std=c++17 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "evidence was applied to a goal it does not conclude: $name" >&2
        exit 1
    fi
    test ! -e "$run/$name"
    if ! grep -qF -- "$expected" "$run/$name.log"; then
        echo "$name was not refused for the reason it fails" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# A premise alone names `b`, so nothing in the goal decides it.
reject undecided_argument \
    "the conclusion of 'through' cannot be applied to what proof 'wrong' claims: the goal does not decide argument 2 of those left out" <<'CPP'
proof through(unsigned a, unsigned b, unsigned c) proves (a == b ==> b == c ==> a == c) {
    assume h : a == b;
    assume k : b == c;
    rewrite h;
    exact k;
}
proof wrong(unsigned x, unsigned z) proves (x == z ==> x == z) {
    assume h : x == z;
    apply through;
    exact h;
}
CPP
reject another_conclusion "at the arguments the goal decides it concludes" <<'CPP'
pure unsigned identity(unsigned x) { return x; }
proof zero_kept(unsigned x) proves (x == 0u ==> identity(x) == 0u) {
    assume h : x == 0u;
    rewrite h;
    refl;
}
proof wrong(unsigned y) proves (y == 0u ==> identity(y) == 1u) {
    assume h : y == 0u;
    apply zero_kept;
    exact h;
}
CPP
reject premise_left_open "proof 'wrong' leaves a goal open" <<'CPP'
pure unsigned identity(unsigned x) { return x; }
proof zero_kept(unsigned x) proves (x == 0u ==> identity(x) == 0u) {
    assume h : x == 0u;
    rewrite h;
    refl;
}
proof wrong(unsigned y) proves (identity(y) == 0u) {
    apply zero_kept;
}
CPP

# SPEC: PROOF-007, PROOF-016, FORALL-001. Specialization preserves every
# implication and the actual argument's definedness, even if it is unused.
reject missing_outer "proof 'wrong' leaves a goal open" <<'CPP'
proof wrong(unsigned x) proves ((x == 0u ==> forall (unsigned i) { x == i }) ==> x == 3u) {
    assume h : x == 0u ==> forall (unsigned i) { x == i };
    apply h(3u);
}
CPP
reject missing_inner "proof 'wrong' leaves a goal open" <<'CPP'
proof wrong(unsigned x) proves ((x == x ==> forall (unsigned i) { x == i ==> forall (unsigned j) { x == j } }) ==> x == 9u) {
    assume h : x == x ==> forall (unsigned i) { x == i ==> forall (unsigned j) { x == j } };
    apply h(1u, 9u);
    refl;
}
CPP
reject exact_drops_premise "'h' establishes the goal only under premises not proven here" <<'CPP'
proof wrong(unsigned x) proves ((x == 0u ==> forall (unsigned i) { x == i }) ==> x == 3u) {
    assume h : x == 0u ==> forall (unsigned i) { x == i };
    exact h(3u);
}
CPP
reject partial_argument "the arguments of 'h' are not shown to be defined" <<'CPP'
proof wrong(unsigned d) proves ((d == d ==> forall (unsigned i) { d == d }) ==> d == d) {
    assume h : d == d ==> forall (unsigned i) { d == d };
    apply h(1u / d);
    refl;
}
CPP
reject wrong_type "cannot be instantiated at a term of type" <<'CPP'
proof wrong(unsigned x) proves ((x == x ==> forall (int i) { i == i }) ==> x == x) {
    assume h : x == x ==> forall (int i) { i == i };
    apply h(x);
    refl;
}
CPP
reject enum_argument "but its quantified parameter has type" <<'CPP'
enum class A : unsigned { one = 1u };
enum class B : unsigned { one = 1u };
proof wrong(B b) proves ((b == b ==> forall (A i) { i == i }) ==> b == b) {
    assume h : b == b ==> forall (A i) { i == i };
    apply h(b);
    refl;
}
CPP
# SPEC: PROOF-012, PROOF-014, PROOFSRC-003, PROOFSRC-004
reject compound_missing "every application premise must be proven here" <<'CPP'
law bounded(unsigned x) expects (x == 0u) proves (x == 0u && (x == 0u || x == 1u));
proof wrong(unsigned x) proves (x == 0u && (x == 0u || x == 1u)) {
    let claim : x == 0u && (x == 0u || x == 1u) = bounded(x);
    exact claim;
}
CPP
reject disjunction_as_side "does not prove what 'claim' states" <<'CPP'
law choice(unsigned x) expects (x < 2u) proves (x == 0u || x == 1u);
proof wrong(unsigned x) proves (x < 2u ==> x == 0u) {
    assume h : x < 2u;
    let claim : x == 0u = choice(x);
    exact claim;
}
CPP

echo 'arguments left out of applied evidence are read off the goal'
