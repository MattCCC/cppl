#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/converted-propositions.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/converted_propositions.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Proof declarations proven: +7$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    test "$("$run/program")" = '3 4'
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = '3 4'

    # SPEC: PROOF-006, PROOF-008, PROOF-009, PROOF-010, PROOF-011, EQ-001, EQ-007, FORALL-001
    "$CPPL" "-std=$standard" "$FIXTURES/statement_binders.cpp" -o "$run/scoped" \
        --cppl-trust-report "--cppl-emit-projection=$run/scoped.cpp" > "$run/report"
    grep -Eq '^Proof declarations proven: +8$' "$run/report"
    grep -Eq '^Laws trusted: +0$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    if grep -Eq 'pointwise|rewrite_under_binders|induction_scope|assume ' "$run/scoped.cpp"; then
        exit 1
    fi
    "$run/scoped"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/scoped.cpp" -o "$run/projected"
    "$run/projected"
done

reject() {
    local name="$1" expected="$2"
    cat > "$run/$name.cpp"
    echo 'int main() { return 0; }' >> "$run/$name.cpp"
    if "$CPPL" -std=c++17 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "evidence for another proposition was accepted: $name" >&2
        exit 1
    fi
    test ! -e "$run/$name"
    if ! grep -qF -- "$expected" "$run/$name.log"; then
        echo "$name was not refused for the reason it fails" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# What a function computes decides the conversion, on each side of a connective.
reject another_premise "does not name the premise this goal supposes" <<'CPP'
pure unsigned after(unsigned x) { return x + 1u; }
proof wrong(unsigned x) proves (Eq<unsigned>(after(x), 3u) ==> Eq<unsigned>(after(x), 4u)) {
    assume h : Eq<unsigned>(x, 3u);
    rewrite h;
    refl;
}
CPP
reject another_conclusion "'kept' does not prove what 'all' states" <<'CPP'
pure unsigned after(unsigned x) { return x + 1u; }
proof kept(unsigned x, unsigned y) proves (x < y ==> Eq<unsigned>(x, x)) { assume h : x < y; refl; }
proof wrong(unsigned x, unsigned y) proves (x < y ==> Eq<unsigned>(after(x), x)) {
    let all : x < y ==> Eq<unsigned>(after(x), x) = kept(x, y);
    exact all;
}
CPP

# SPEC: PROOF-008, PROOF-010, FORALL-001. A statement binder must not
# capture a binder introduced only by the goal, even under a provable goal.
reject capture "does not name the premise this goal supposes" <<'CPP'
proof wrong() proves (forall (unsigned i) { (forall (unsigned j) { i == 0u }) ==> i == i }) {
    assume h : forall (unsigned j) { j == 0u };
    refl;
}
CPP
reject name_twice "has no matching premise to stand for" <<'CPP'
pure unsigned id(unsigned x) { return x; }
proof wrong(unsigned a) proves (a == 0u ==> a == a) {
    assume first : id(a) == 0u;
    assume second : a == 0u;
    refl;
}
CPP
reject unrelated_case "has no matching premise to stand for" <<'CPP'
enum class E : unsigned { one = 1u };
pure unsigned next(unsigned x) { return x + 1u; }
proof wrong(E s) proves (s == s) {
    cases s {
        E::one => { assume other : static_cast<unsigned>(s) == next(1u); refl; }
        unnamed(v) => { refl; }
    }
}
CPP
# SPEC: PROOF-011. The local binder cannot become an outer rewrite argument.
reject local_rewrite "does not establish an equality" <<'CPP'
pure unsigned id(unsigned x) { return x; }
proof pointwise(unsigned x) proves (id(x) == x) { refl; }
proof wrong(unsigned x) proves (x == x && (forall (unsigned i) { id(i) == i })) {
    rewrite pointwise;
    refl;
}
CPP

echo 'definitional conversion of propositions checked'
