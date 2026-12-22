#!/usr/bin/env bash
# SPEC: FORALL-003 CONTRACT-003 CONTRACT-024 PROOF-017 PROOF-019 SCHEMA-077
# A refused syntax rule is one error at its exact token, with no follow-up
# error, under every supported standard, and no object or evidence is
# written: a chain of `<==>` without parentheses, a clause out of order, a
# second `proves` or `invariant`, a binding proved by a body without the
# proposition it proves, and a binding written with the withdrawn `const`
# spellings. Independent defects of one unit are each reported
# once, at their own position. Each message of these rules cites its rule.
set -euo pipefail
cppl=$1
mkdir -p "$3"
work=$(mktemp -d "$3/single-syntax-errors.XXXXXXXX")

# count_ending FILE PREFIX TEXT: how many lines of FILE contain PREFIX and
# end with TEXT.
count_ending() {
    local line count=0
    while IFS= read -r line; do
        if [[ $line == *"$2"* && $line == *"$3" ]]; then
            count=$((count + 1))
        fi
    done < "$1"
    echo "$count"
}

# reject POSITION|REASON... POSITION~NOTE...: every standard refuses the unit
# on stdin with exactly the listed errors, each once, at line:column POSITION
# and ending with REASON, each listed NOTE once at its POSITION, and writes no
# object or evidence.
reject() {
    local dir expected position prefix reason errors=0
    dir=$(mktemp -d "$work/case.XXXXXXXX")
    cat > "$dir/unit.cpp"
    for expected in "$@"; do
        if [[ $expected == *"|"* ]]; then
            errors=$((errors + 1))
        fi
    done
    for standard in c++17 c++20 c++23; do
        if "$cppl" "-std=$standard" -c "$dir/unit.cpp" -o "$dir/$standard.o" \
            --cppl-emit-evidence="$dir/$standard.ev" > "$dir/log" 2>&1; then
            cat "$dir/unit.cpp" >&2
            echo "accepted under $standard" >&2
            exit 1
        fi
        for expected in "$@"; do
            if [[ $expected == *"|"* ]]; then
                position=${expected%%|*}
                reason=${expected#*|}
                prefix="unit.cpp:$position: error ["
            else
                position=${expected%%~*}
                reason=${expected#*~}
                prefix="unit.cpp:$position: note: "
            fi
            if [ "$(count_ending "$dir/log" "$prefix" "$reason")" -ne 1 ]; then
                echo "expected '$reason' once at $position under $standard" >&2
                cat "$dir/log" >&2
                exit 1
            fi
        done
        if [ "$(grep -c ': error \[' "$dir/log")" -ne "$errors" ]; then
            echo "expected exactly $errors error(s) under $standard" >&2
            cat "$dir/log" >&2
            exit 1
        fi
        test ! -e "$dir/$standard.o"
        test ! -s "$dir/$standard.ev"
    done
}

chain="'<==>' does not associate: parenthesize one side of the chain"
clauses="(SPEC.md CONTRACT-003, CONTRACT-024)"
order="(the order is every 'expects', then 'invariant', then every 'ensures' or the 'proves', then 'decreases') $clauses"
once="combine conjoined predicates with '&&' $clauses"
stated="a binding proved by a body states the proposition it proves"
write_stated="write 'let h : P = { ... }' (SPEC.md PROOF-017)"

# FORALL-003: a chain of equivalences in a C++ clause and in a mathematical
# Law, refused at its second `<==>`.
reject "2:23|$chain (SPEC.md FORALL-003)" <<'CPP'
verified bool same(bool a, bool b)
    ensures (a <==> b <==> result)
{
    return a == b;
}
CPP
reject "3:22|mathematical declaration 'same': $chain before '<==>' (SPEC.md FORALL-003)" <<'CPP'
law same(@Prop P, @Prop Q, @Prop R)
    expects (P)
    proves (P <==> Q <==> R);
CPP

# CONTRACT-003, CONTRACT-024: every `expects`, then `invariant`, then every
# `ensures` or the one `proves`; the clause out of place is the error.
reject "3:5|'expects' must precede the conclusion clause $order" <<'CPP'
verified int f(int a)
    ensures (result == a)
    expects (a > 0)
{
    return a;
}
CPP
reject "3:5|use one 'proves' clause; $once" <<'CPP'
law twice(unsigned x)
    proves (x == x)
    proves (x <= x);
CPP
reject "4:5|use one 'invariant' clause; $once" <<'CPP'
verified int f(int a)
    expects (a > 0)
    invariant (a > 1)
    invariant (a > 2)
    ensures (result == a)
{
    return a;
}
CPP

# A binding proved by a body states its proposition, in a concrete proof and
# in the body of a mathematical Law; the body is not refused a second time.
reject "5:13|$stated" "5:13~$write_stated" <<'CPP'
law refl_eq(unsigned x) proves (x == x);
proof p(unsigned x)
    proves (x == x)
{
    let h = {
        exact refl_eq(x);
    }
    exact h;
}
CPP
reject "6:13|$stated" "6:13~$write_stated" <<'CPP'
law refl_eq(@Z x)
    proves (x == x);
law twice(@Z a)
    proves (a == a)
{
    let h = {
        exact refl_eq(a);
    }
}
CPP

# The withdrawn `const` spellings of a binding are no statement of a proof
# body: the ordinary refusal of a word that begins none, once, at `const`, in
# a concrete proof and in the body of a mathematical Law, and nothing names a
# spelling of its own.
statement="'const' does not begin a proof statement this implementation supports"
reject "5:5|$statement" <<'CPP'
law same(unsigned x) proves (x == x);
proof uses(unsigned x)
    proves (x == x)
{
    const proof<x == x> h = same(x);
    exact h;
}
CPP
reject "5:5|$statement" <<'CPP'
law idem(@Type T, @Fn<T, T, T> op, T a)
    expects (i : forall(T x){op(x, x) == x})
    proves (op(a, a) == a)
{
    const proof h = i(a);
    exact h;
}
CPP
reject "5:5|$statement" <<'CPP'
law idem(@Type T, @Fn<T, T, T> op, T a)
    expects (i : forall(T x){op(x, x) == x})
    proves (op(a, a) == a)
{
    const @Z n = @Z(1);
    exact i(a);
}
CPP

# Independent defects of declarations are each reported once.
reject "3:5|'expects' must precede the conclusion clause $order" \
    "9:5|use one 'proves' clause; $once" \
    "15:13|$stated" <<'CPP'
verified int f(int a)
    ensures (result == a)
    expects (a > 0)
{
    return a;
}
law twice(unsigned x)
    proves (x == x)
    proves (x <= x);
law refl_eq(unsigned x) proves (x == x);
proof p(unsigned x)
    proves (x == x)
{
    let k = refl_eq(x);
    let h = {
        exact k;
    }
    exact h;
}
CPP

# Old arrows in two clauses of one unit are each Clang's error once, and the
# pointer member access beside `==>` between them is none.
reject "2:19|member reference type 'bool' is not a pointer" "16:22|expected expression" <<'CPP'
verified bool implies(bool a, bool b)
    ensures (a -> b)
{
    return !a || b;
}
struct Cell {
    bool ready;
};
verified bool ready_of(const Cell* p)
    expects (p != nullptr ==> p->ready)
    ensures (p != nullptr ==> result == p->ready)
{
    return p != nullptr && p->ready;
}
verified bool same(bool a, bool b)
    ensures (result <-> (a == b))
{
    return a == b;
}
CPP

# Each chain in a C++ clause is reported once, at its own second `<==>`.
reject "2:23|$chain (SPEC.md FORALL-003)" "7:28|$chain (SPEC.md FORALL-003)" <<'CPP'
verified bool f(bool a, bool b)
    ensures (a <==> b <==> result)
{
    return a == b;
}
verified bool g(bool a, bool b)
    ensures (result <==> a <==> b)
{
    return a == b;
}
CPP
