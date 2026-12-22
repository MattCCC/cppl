#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/applied-laws.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/applied_laws.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Laws proven: +5$' "$run/report"
    grep -Eq '^Proof declarations proven: +4$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    test "$("$run/program")" = 5
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = 5
done

reject() {
    local name="$1" expected="$2"
    {
        echo 'pure unsigned identity(unsigned x) { return x; }'
        echo 'law kept(unsigned x) expects (x == 0u) proves (identity(x) == 0u);'
        cat
        echo 'int main() { return 0; }'
    } > "$run/$name.cpp"
    if "$CPPL" -std=c++17 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "a law application was accepted: $name" >&2
        exit 1
    fi
    test ! -e "$run/$name"
    if ! grep -qF -- "$expected" "$run/$name.log"; then
        echo "$name was not refused for the reason it fails" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# SPEC: LAW-001, LAW-002, LAW-004. Invalid clauses may not turn a conditional
# Law into an unconditional theorem or a trusted assumption.
reject duplicate_requires "'both' does not prove what proof 'later' claims" <<'CPP'
law both(unsigned x) expects (x == 0u) expects (x <= 1u) proves (identity(x) == 0u);
law later(unsigned x) expects (x <= 1u) proves (identity(x) == 0u) { exact both(x); }
CPP
reject after_conclusion "'expects' must precede the conclusion clause" <<'CPP'
trusted law wrong(unsigned x) proves (x == 0u) expects (x == 0u);
law later(unsigned x) proves (x == 0u) { exact wrong(x); }
CPP
reject repeated_conclusion "use one 'proves' clause" <<'CPP'
law wrong(unsigned x) proves (x == x) proves (x == 0u) { refl; }
CPP
reject runtime_conclusion "a Law conclusion uses 'proves', never 'ensures'" <<'CPP'
law wrong(unsigned x) ensures (x == x);
CPP
reject mixed_conclusion "a Law conclusion uses 'proves', never 'ensures'" <<'CPP'
trusted law wrong(unsigned x) proves (x == x) ensures (x == 0u);
CPP
reject trusted_with_body "an assumption cannot also have a proof body" <<'CPP'
trusted law wrong(unsigned x) proves (x == x) { refl; }
CPP

reject used_as_a_value \
    "law 'kept' is applied inside a C++ expression, and a Law application states a proposition and has no value" <<'CPP'
law wrong(unsigned x) proves (kept(x) == true);
CPP
# The application states an implication, never its conclusion, and its
# premise is not proven where 'exact' stands (PROOF-016).
reject conclusion_alone "'h' establishes the goal only under premises not proven here" <<'CPP'
proof wrong(unsigned x) proves (kept(x) ==> identity(x) == 0u) {
    assume h : kept(x);
    exact h;
}
CPP
reject negated_truth "law 'wrong' is not proven" <<'CPP'
law wrong(unsigned x) proves (!kept(x));
CPP
# SPEC: SPECEXPR-002. The right disjunct holds unconditionally. Evaluating
# the negated application on the left still owes a nonzero divisor.
reject negated_undefined_argument "law 'wrong' is not proven" <<'CPP'
law wrong(unsigned x) proves (!kept(1u / x) || x == x);
CPP
# A division by zero states nothing, so supposing it proves nothing.
reject undefined_premise "law 'wrong' is not proven" <<'CPP'
trusted law quotient(unsigned x, unsigned d) proves (x / d <= x);
law wrong(unsigned x) proves (quotient(x, 0u) ==> x == 1u);
CPP

# A law is stated once every law it applies is, so none is ever stated by way of
# itself: alone, under a connective or in its own premise.
reject applies_itself "it applies law 'loop', which is not stated to the formal core before it" <<'CPP'
law loop(unsigned x) proves (loop(x));
CPP
reject applies_itself_under_a_connective \
    "it applies law 'loop', which is not stated to the formal core before it" <<'CPP'
law loop(unsigned x) proves (x == 0u ==> loop(x));
CPP
reject supposes_itself "it applies law 'loop', which is not stated to the formal core before it" <<'CPP'
law loop(unsigned x) expects (loop(x)) proves (identity(x) == 0u);
CPP
# A law declared later is not found, which leaves no way round through another.
reject through_another_law "use of undeclared identifier 'second'" <<'CPP'
law first(unsigned x) proves (second(x));
law second(unsigned x) proves (first(x));
CPP
# Nor do proofs of two laws, one stated by applying the other, establish both.
reject circular_evidence "depends on itself through the proofs it uses" <<'CPP'
law first(unsigned x) proves (identity(x) == 0u);
law second(unsigned x) proves (first(x));
proof one(unsigned x) proves (first(x)) { exact two(x); }
proof two(unsigned x) proves (second(x)) { exact one(x); }
CPP
# Applying a trusted law states what it claims and never grants it.
reject trusted_statement "law 'wrong' is not proven" <<'CPP'
trusted law claimed(unsigned x) proves (identity(x) == 0u);
law wrong(unsigned x) proves (claimed(x));
CPP

echo 'laws applied inside propositions checked'
