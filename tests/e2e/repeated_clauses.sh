#!/usr/bin/env bash
# Repeated 'expects' and 'ensures' clauses (SPEC.md CONTRACT-003, CONTRACT-024).
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/repeated-clauses.XXXXXX")

# SPEC: CONTRACT-024. Every clause is read by every reader of the contract:
# the body proves each postcondition, a caller owes each precondition and is
# given each postcondition, a declaration's clauses reach the definition, and
# the clauses erase from the program.
for standard in c++17 c++20 c++23; do
    "$CPPL" "-std=$standard" "$FIXTURES/repeated_clauses.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    test "$("$run/program")" = 114
    if grep -Eq '(expects|ensures) \(' "$run/runtime.cpp"; then
        echo "a contract clause survived erasure ($standard)" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = 114
done

accept() {
    local name="$1"
    cat > "$run/$name.cpp"
    if ! "$CPPL" -std=c++20 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "$name was refused" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

reject() {
    local name="$1"
    shift
    cat > "$run/$name.cpp"
    if "$CPPL" -std=c++20 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "$name was accepted" >&2
        exit 1
    fi
    test ! -e "$run/$name"
    for expected in "$@"; do
        if ! grep -Eq -- "$expected" "$run/$name.log"; then
            echo "$name was not refused for the reason it fails: $expected" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

# unowed <name> <line:column>...: the refusal of <name> names no clause there.
unowed() {
    local name="$1" place
    shift
    for place in "$@"; do
        if grep -Eq -- "the clause written at .*$name\.cpp:$place\$" "$run/$name.log"; then
            echo "$name was told it owes the clause at $place" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

# A Law's premise is the conjunction of its 'expects' clauses: it is proven
# under both, and a proof citing it owes both.
accept law_premises <<'CPP'
law between(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u);

law at_one(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u)
{
    exact between(x);
}

int main() { return 0; }
CPP
reject law_second_premise_owed "'between' does not prove what law 'later' claims" \
    "the precondition owed here is the clause written at .*law_second_premise_owed.cpp:3:5" <<'CPP'
law between(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u);

law later(unsigned x)
    expects (x >= 1u)
    proves (x == 1u)
{
    exact between(x);
}

int main() { return 0; }
CPP
unowed law_second_premise_owed 2:5

# SPEC: CONTRACT-024, PROOF-016. Whichever statement uses the Law, its refusal
# names each clause that is not established there and none that is: the first
# or the second, or both where nothing stands.
reject exact_second_clause "'between' establishes the goal only under premises not proven here" \
    "the precondition owed here is the clause written at .*exact_second_clause.cpp:3:5" <<'CPP'
law between(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u);

proof later(unsigned x)
    proves (x >= 1u ==> x == 1u)
{
    assume low : x >= 1u;
    exact between(x);
}

int main() { return 0; }
CPP
unowed exact_second_clause 2:5
reject exact_every_clause "'between' establishes the goal only under premises not proven here" \
    "the precondition owed here is the clause written at .*exact_every_clause.cpp:2:5" \
    "the precondition owed here is the clause written at .*exact_every_clause.cpp:3:5" <<'CPP'
law between(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u);

proof later(unsigned x)
    proves (x == 1u)
{
    exact between(x);
}

int main() { return 0; }
CPP
# The first clause follows from what stands there and is not written there.
reject contradiction_second_clause \
    "'between' does not establish an equality, so it cannot state a contradiction" \
    "the precondition owed here is the clause written at .*contradiction_second_clause.cpp:3:5" <<'CPP'
law between(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u);

proof later(unsigned x)
    proves (x >= 2u ==> x == 5u)
{
    assume high : x >= 2u;
    contradiction between(x);
}

int main() { return 0; }
CPP
unowed contradiction_second_clause 2:5
reject let_first_clause "'between' does not prove what 'one' states" \
    "the precondition owed here is the clause written at .*let_first_clause.cpp:2:5" <<'CPP'
law between(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u);

proof later(unsigned x)
    proves (x <= 1u ==> x == 1u)
{
    assume high : x <= 1u;
    let one : x == 1u = between(x);
    exact one;
}

int main() { return 0; }
CPP
unowed let_first_clause 3:5
reject rewrite_second_clause \
    "'between' does not establish an equality, so there is nothing for it to rewrite" \
    "the precondition owed here is the clause written at .*rewrite_second_clause.cpp:3:5" <<'CPP'
law between(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u);

proof later(unsigned x)
    proves (x >= 1u ==> x + 1u == 2u)
{
    assume low : x >= 1u;
    rewrite between(x);
    refl;
}

int main() { return 0; }
CPP
unowed rewrite_second_clause 2:5
# 'apply' leaves the premise to the statements after it, and here there is none.
reject apply_second_clause "proof 'later' leaves a goal open" \
    "the statement at .*apply_second_clause.cpp:10:5 applies law 'between', which supposes it" \
    "the precondition owed here is the clause written at .*apply_second_clause.cpp:3:5" <<'CPP'
law between(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u);

proof later(unsigned x)
    proves (x >= 1u ==> x == 1u)
{
    assume low : x >= 1u;
    apply between(x);
}

int main() { return 0; }
CPP
unowed apply_second_clause 2:5
# The premise is a goal even where one standing there states it, so the one
# clause of a Law is named.
reject apply_only_clause "proof 'later' leaves a goal open" \
    "the statement at .*apply_only_clause.cpp:9:5 applies law 'at_least', which supposes it" \
    "the precondition owed here is the clause written at .*apply_only_clause.cpp:2:5" <<'CPP'
law at_least(unsigned x)
    expects (x == 1u)
    proves (x >= 1u);

proof later(unsigned x)
    proves (x == 1u ==> x >= 1u)
{
    assume one : x == 1u;
    apply at_least(x);
}

int main() { return 0; }
CPP
# A trusted Law is assumed under its clauses and owes them as any Law does.
reject trusted_second_clause "'between' establishes the goal only under premises not proven here" \
    "the precondition owed here is the clause written at .*trusted_second_clause.cpp:3:5" <<'CPP'
trusted law between(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u);

proof later(unsigned x)
    proves (x >= 1u ==> x == 1u)
{
    assume low : x >= 1u;
    exact between(x);
}

int main() { return 0; }
CPP
unowed trusted_second_clause 2:5
# A runtime path that cannot occur: its facts establish the first clause.
reject path_second_clause "'settled' does not establish an equality, so it cannot state a contradiction" \
    "every application premise, including refinement membership, must be proven on this path" \
    "the precondition owed here is the clause written at .*path_second_clause.cpp:8:5" <<'CPP'
law between(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u);

law settled(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u)
{
    exact between(x);
}

verified unsigned capped(unsigned x)
    expects (x >= 1u)
    ensures (result <= 9u)
{
    if (x > 9u) {
        contradiction settled(x);
    }
    return x;
}

int main() { return capped(3u) == 3u ? 0 : 1; }
CPP
unowed path_second_clause 2:5 3:5 7:5

# The clause is that of the Law the evidence establishes, whether the statement
# names that Law, whose proof is its body, or the proof that discharges it.
reject body_second_clause "'settled' establishes the goal only under premises not proven here" \
    "the precondition owed here is the clause written at .*body_second_clause.cpp:8:5" <<'CPP'
law between(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u);

law settled(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u)
{
    exact between(x);
}

proof later(unsigned x)
    proves (x >= 1u ==> x == 1u)
{
    assume low : x >= 1u;
    exact settled(x);
}

int main() { return 0; }
CPP
unowed body_second_clause 2:5 3:5 7:5
reject proof_second_clause "'settled_holds' establishes the goal only under premises not proven here" \
    "the precondition owed here is the clause written at .*proof_second_clause.cpp:8:5" <<'CPP'
law between(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u);

law settled(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u);

proof settled_holds(unsigned x)
    proves (settled(x))
{
    exact between(x);
}

proof later(unsigned x)
    proves (x >= 1u ==> x == 1u)
{
    assume low : x >= 1u;
    exact settled_holds(x);
}

int main() { return 0; }
CPP
unowed proof_second_clause 2:5 3:5 7:5

# A premise is named as a clause only where it is one. The proof of an instance
# owes what the clauses state of its own arguments, not of the statement's, and
# the membership of a refined parameter is written in no clause.
reject instance_owes_no_clause "'shifted' establishes the goal only under premises not proven here" <<'CPP'
law between(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u);

law settled(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u)
{
    exact between(x);
}

proof shifted(unsigned x)
    proves (settled(x + 1u))
{
    exact settled(x + 1u);
}

proof later(unsigned x)
    proves (x + 1u == 1u)
{
    exact shifted(x);
}

int main() { return 0; }
CPP
unowed instance_owes_no_clause 2:5 3:5 7:5 8:5
reject membership_is_no_clause "'kept' establishes the goal only under premises not proven here" <<'CPP'
type Small = unsigned where (self < 10u);

law kept(Small s)
    expects (s >= 1u)
    proves (s + 1u <= 10u);

proof later(unsigned x)
    proves (x >= 1u ==> x + 1u <= 10u)
{
    assume low : x >= 1u;
    exact kept(x);
}

int main() { return 0; }
CPP
unowed membership_is_no_clause 4:5
# Evidence that concludes something else is refused for that: establishing its
# clauses would not make it state the goal.
reject other_conclusion_owes_no_clause "'between' does not prove what proof 'later' claims" <<'CPP'
law between(unsigned x)
    expects (x >= 1u)
    expects (x <= 1u)
    proves (x == 1u);

proof later(unsigned x)
    proves (x >= 1u ==> x == 2u)
{
    exact between(x);
}

int main() { return 0; }
CPP
unowed other_conclusion_owes_no_clause 2:5 3:5

# Each precondition is its own call obligation, and its diagnostic names the
# clause the caller does not establish.
reject caller_second_precondition "call-site precondition for 'use -> pick' is not proven" \
    "the precondition owed here is the clause written at .*caller_second_precondition.cpp:3:5" <<'CPP'
verified int pick(int a, int b)
    expects (a >= 0)
    expects (b > 0)
    ensures (result >= a)
    ensures (result >= b)
{
    return a > b ? a : b;
}

verified int use(int x)
    expects (x > 1)
    ensures (result >= x)
{
    return pick(x, 0);
}

int main() { return use(2) == 2 ? 0 : 1; }
CPP

# A later precondition defined only under an earlier one: a caller that does
# not establish the earlier one is refused at that clause.
reject caller_guard_precondition "the precondition owed here is the clause written at .*caller_guard_precondition.cpp:2:5" <<'CPP'
verified unsigned quotient(unsigned x, unsigned y)
    expects (y != 0u)
    expects (x / y >= 1u)
    ensures (result == x / y)
{
    return x / y;
}

verified unsigned use(unsigned x)
    ensures (result == 0u || result != 0u)
{
    return quotient(x, 0u);
}

int main() { return 0; }
CPP

# A false second postcondition is not proven: no clause is dropped.
reject second_postcondition_false "does not satisfy its contract" "to prove: .*x \+ x > x \+ x" <<'CPP'
verified int twice(int x)
    expects (x >= 0)
    expects (x < 1000)
    ensures (result >= x)
    ensures (result > x + x)
{
    return x + x;
}

int main() { return twice(1) == 2 ? 0 : 1; }
CPP

# A caller is given each postcondition, and no more than all of them.
reject caller_given_no_more "does not satisfy its contract" <<'CPP'
verified int pick(int a, int b)
    expects (a >= 0)
    expects (b > 0)
    ensures (result >= a)
    ensures (result >= b)
{
    return a > b ? a : b;
}

verified int use(int x)
    expects (x > 1)
    ensures (result == x)
{
    return pick(x, 1);
}

int main() { return 0; }
CPP

# Declarations of one function state the same clauses in the same order.
reject reordered_declaration "states a different contract from its earlier one" <<'CPP'
verified unsigned halve(unsigned x)
    expects (x % 2u == 0u)
    expects (x < 1000u)
    ensures (result + result == x)
    ensures (result < 500u);

verified unsigned halve(unsigned x)
    expects (x < 1000u)
    expects (x % 2u == 0u)
    ensures (result < 500u)
    ensures (result + result == x)
{
    return x / 2u;
}

int main() { return 0; }
CPP
reject merged_declaration "states a different contract from its earlier one" <<'CPP'
verified unsigned halve(unsigned x)
    expects (x % 2u == 0u)
    expects (x < 1000u)
    ensures (result + result == x);

verified unsigned halve(unsigned x)
    expects (x % 2u == 0u && x < 1000u)
    ensures (result + result == x)
{
    return x / 2u;
}

int main() { return 0; }
CPP

# A clause that is refused is reported at that clause, not at the first one.
reject constructor_second_clause "constructor_second_clause.cpp:8:9: error.*reads member 'this->spare', which its construction leaves without a value" <<'CPP'
struct Gauge {
    unsigned level;
    unsigned spare;

    verified Gauge(unsigned start)
        expects (start < 100u)
        ensures (level == start)
        ensures (spare == 0u)
        : level(start)
    {
    }
};

int main() { return 0; }
CPP

# Out of order: every 'expects', then 'invariant', then every 'ensures', then
# 'decreases'. The diagnostic names the order.
reject expects_after_ensures "expects_after_ensures.cpp:4:5: error.*'expects' must precede the conclusion clause \(the order is every 'expects', then 'invariant', then every 'ensures' or the 'proves', then 'decreases'\)" <<'CPP'
verified unsigned out_of_order(unsigned x)
    expects (x < 10u)
    ensures (result == x)
    expects (x < 5u)
{
    return x;
}

int main() { return 0; }
CPP
reject repeated_invariant "use one 'invariant' clause" <<'CPP'
verified unsigned twice_invariant(unsigned x)
    expects (x < 10u)
    invariant (x < 20u)
    invariant (x < 30u)
    ensures (result == x)
{
    return x;
}

int main() { return 0; }
CPP

# SPEC: CONTRACT-024, SPECEXPR-007. A Law's premise is well defined before it
# is assumed: a later 'expects' clause is defined under the earlier ones, and
# the same clauses in the other order are refused at the premise, as is an
# undefined operation guarded only inside its own clause's right operand.
accept premise_defined_by_earlier <<'CPP'
law ordered(unsigned x, unsigned y)
    expects (y != 0u)
    expects (x / y >= 1u)
    proves (x / y >= 1u);

int main() { return 0; }
CPP

reject premise_defined_by_later \
    "premise_defined_by_later.cpp:2:5: error.*each 'expects' clause of law 'ordered' must be well defined under the clauses before it" \
    "to prove: y != 0" <<'CPP'
law ordered(unsigned x, unsigned y)
    expects (x / y >= 1u)
    expects (y != 0u)
    proves (x / y >= 1u);

int main() { return 0; }
CPP

reject premise_guarded_after "each 'expects' clause of law 'ordered' must be well defined" <<'CPP'
law ordered(unsigned x, unsigned y)
    expects (x / y >= 1u && y != 0u)
    proves (x / y >= 1u);

int main() { return 0; }
CPP

# SPEC: SPECEXPR-002, SPECEXPR-008. An existential premise is defined where its
# body is defined at every value of its binders, which needs no witness (no
# term names a sequence), or at some value; one whose body is defined at no
# value is refused, and a guard of an earlier conjunct of its body counts.
accept premise_existential_every_value <<'CPP'
law zeros(@Seq<@Z> s)
    expects (exists (@Seq<@N> p) { size(p) == size(s) && forall (@N i) { i < size(p) ==> at(p, i) == @N(0) } })
    proves (size(s) == size(s));

int main() { return 0; }
CPP
accept premise_existential_some_value <<'CPP'
law some(unsigned y)
    expects (exists (unsigned x) { 7u / x == y })
    proves (y == y);

int main() { return 0; }
CPP
accept premise_existential_witness_in_scope <<'CPP'
law first(@Seq<@Z> s)
    expects (@N(0) < size(s))
    expects (exists (@Seq<@Z> p) { at(p, @N(0)) == at(s, @N(0)) })
    proves (size(s) == size(s));

int main() { return 0; }
CPP
reject premise_existential_no_value \
    "premise_existential_no_value.cpp:2:5: error.*each 'expects' clause of law 'hidden' must be well defined under the clauses before it" \
    "counterexample: .*y = 0" <<'CPP'
law hidden(unsigned y)
    expects (exists (unsigned x) { 7u / y == x })
    proves (y != 0u);

int main() { return 0; }
CPP
reject premise_existential_unguarded_read "each 'expects' clause of law 'first' must be well defined" <<'CPP'
law first(@Seq<@Z> s)
    expects (exists (@Seq<@Z> p) { at(p, @N(0)) == at(s, @N(0)) })
    proves (size(s) == size(s));

int main() { return 0; }
CPP

# SPEC: SPECEXPR-009, EXPR-020. A comma in a C++ clause is the C++ comma
# operator, so it makes no list of premises: premises are written as clauses of
# their own. A clause that is a comma expression would state its right operand
# alone and is refused, whether that proves the Law or not. In an operand the
# left one is evaluated, owes its definedness and has no effect.
accept premises_as_clauses <<'CPP'
law chain(int a, int b, int c)
    expects (a < b)
    expects (b < c)
    proves (a < c);

int main() { return 0; }
CPP
comma_premise='cpp:2:19: error \[unsupported-semantics\]: this proposition is a comma expression, .*\(SPEC\.md SPECEXPR-009\)$'
reject comma_premise_needs_both "$comma_premise" <<'CPP'
law chain(int a, int b, int c)
    expects (a < b, b < c)
    proves (a < c);

int main() { return 0; }
CPP
reject comma_premise_needs_right "$comma_premise" <<'CPP'
law chain(int a, int b, int c)
    expects (a < b, b < c)
    proves (b < c);

int main() { return 0; }
CPP
reject comma_left_undefined "each 'expects' clause of law 'ratio' must be well defined" <<'CPP'
law ratio(unsigned x, unsigned y)
    expects ((x / y, y) != 0u)
    proves (y != 0u);

int main() { return 0; }
CPP
reject comma_left_effect "the precondition of verified function 'first' is not modeled by this implementation: it writes 'a' with '=' at line 2" <<'CPP'
verified int first(int a)
    expects ((a = 1, a) < 10)
    ensures (result == a)
{
    return a;
}

int main() { return first(1) == 1 ? 0 : 1; }
CPP
