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
reject law_second_premise_owed "'between' does not prove what proof 'later' claims" \
    <<'CPP'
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

# SPEC: EXPR-020. A comma in a C++ clause is the C++ comma operator: its left
# operand is evaluated, owes its definedness and has no effect, and the clause
# states the right operand. A comma makes no list of premises: premises are
# written as clauses of their own.
accept premises_as_clauses <<'CPP'
law chain(int a, int b, int c)
    expects (a < b)
    expects (b < c)
    proves (a < c);

int main() { return 0; }
CPP
reject comma_premise_is_right_operand "law 'chain' is not proven" "assuming: b < c" <<'CPP'
law chain(int a, int b, int c)
    expects (a < b, b < c)
    proves (a < c);

int main() { return 0; }
CPP
accept comma_premise_states_right <<'CPP'
law chain(int a, int b, int c)
    expects (a < b, b < c)
    proves (b < c);

int main() { return 0; }
CPP
reject comma_left_undefined "each 'expects' clause of law 'ratio' must be well defined" <<'CPP'
law ratio(unsigned x, unsigned y)
    expects (x / y > 0u, y != 0u)
    proves (y != 0u);

int main() { return 0; }
CPP
reject comma_left_effect "the precondition of verified function 'first' is not modeled by this implementation: it writes 'a' with '=' at line 2" <<'CPP'
verified int first(int a)
    expects ((a = 1, a < 10))
    ensures (result == a)
{
    return a;
}

int main() { return first(1) == 1 ? 0 : 1; }
CPP
