#!/usr/bin/env bash
# SPEC: SCHEMA-070 SCHEMA-073 SCHEMA-074 SCHEMA-075 SCHEMA-077 SCHEMA-078 SCHEMA-084 PROOF-012 PROOF-016
# GRAMMAR 5 in the body of a mathematical Law: `apply` and `refl` proven in
# every standard, and the refusal of each rule of the body that no other
# test pins: `refl` on a proposition that is no reflexive equality,
# qualified evidence in `exact`, `let` and `rewrite`, a proof binding whose
# right side is no evidence, a `decompose` arm other than `components`, a
# definition applied to arguments it does not take, and the place at which
# the goal that a body leaves open is refused.
set -euo pipefail
cppl=$1
recheck=$5
mkdir -p "$3"
cd "$(mktemp -d "$3/proof-grammar.XXXXXXXX")"

# proven NAME COUNT: every claim of the unit is proven, none assumed, and
# the evidence is the same in every standard.
proven() {
    local name=$1 count=$2
    cat > "$name.cpp"
    for std in c++17 c++20 c++23; do
        "$cppl" -std=$std -fsyntax-only "$name.cpp" --cppl-emit-evidence="$name.$std.ev"
        "$recheck" "$name.$std.ev" > "$name.report.$std"
        grep -Fq "$count proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $count obligations," \
            "$name.report.$std"
    done
    cmp "$name.c++17.ev" "$name.c++20.ev"
    cmp "$name.c++20.ev" "$name.c++23.ev"
}

# refuse NAME POSITION MESSAGE: every standard refuses the unit with an
# error at line:column POSITION that states MESSAGE, and writes no evidence.
refuse() {
    local name=$1 position=$2 message=$3
    cat > "$name.cpp"
    for std in c++17 c++20 c++23; do
        if "$cppl" -std=$std -fsyntax-only "$name.cpp" --cppl-emit-evidence="$name.ev" 2> "$name.err"; then
            echo "$name was accepted under $std" >&2
            exit 1
        fi
        grep -F "$name.cpp:$position: error [" "$name.err" | { grep -Fq "$message" && cat > /dev/null; } || { cat "$name.err" >&2; exit 1; }
        test ! -e "$name.ev"
    done
}

# GRAMMAR 5.3, 5.1. `apply` closes the goal with an earlier Law or a fact
# at its terms, its antecedents established from the facts in scope; `refl`
# closes a reflexive equality.
proven statements 4 <<'CPP'
law base(@Type T,@Fn<T,@Prop> P,T y) expects(h : P(y)) proves(P(y) || P(y));
law fact(@Type T,@Fn<T,@Prop> P,T y) expects(h : P(y)) proves(P(y) || P(y))
{
    apply base(P,y);
}
law premise(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T y) expects(e : forall(T x){ P(x) ==> Q(x) },h : P(y)) proves(Q(y))
{
    apply e(y);
}
law reflexive(@Type T,@Fn<T,T> f,T y) proves(f(y) == f(y))
{
    refl;
}
CPP

# GRAMMAR 5.1. `refl` proves no other proposition, even one the facts give.
refuse notEquality 3:5 "refl needs an equality whose sides are definitionally equal" <<'CPP'
law notEquality(@Fn<@Z,@Prop> P,@Z a) expects(h : P(a)) proves(P(a))
{
    refl;
}
CPP

# PROOF-012. Evidence is a fact in scope or an earlier Law of the unit,
# named without a qualifier, in every statement that takes evidence.
qualified="a qualified name is not evidence in the proof of a mathematical Law"
refuse qualifiedExact 4:5 "$qualified" <<'CPP'
law base(@Type T,T y) proves(y == y);
law q(@Type T,T y) proves(y == y)
{
    exact laws::base(y);
}
CPP
refuse qualifiedLet 4:5 "$qualified" <<'CPP'
law base(@Type T,T y) proves(y == y);
law q(@Type T,T y) proves(y == y)
{
    let h = laws::base(y);
    exact h;
}
CPP
refuse qualifiedRewrite 5:5 "$qualified" <<'CPP'
law comm(@Type T,@Fn<T,T,T> op,T a,T b) expects(c : forall(T x,T y){op(x,y) == op(y,x)}) proves(op(a,b) == op(b,a));
law q(@Type T,@Fn<T,T,T> op,@Fn<T,@Prop> P,T a,T b)
    expects(c : forall(T x,T y){op(x,y) == op(y,x)},h : P(op(b,a))) proves(P(op(a,b)))
{
    rewrite laws::comm(op,a,b);
    exact h;
}
CPP

# SCHEMA-077, SCHEMA-078. A binding of a proposition is proven by evidence or
# a body, never by a value.
refuse valueEvidence 3:5 "the evidence of 'k' is a fact in scope or an earlier Law" <<'CPP'
law valueEvidence(@Z a,@Fn<@Z,@Prop> P) expects(h : P(a)) proves(P(a))
{
    let k : P(a) = a + a;
    exact h;
}
CPP

# SCHEMA-084. `decompose` has the one arm `components(...)`.
refuse otherArm 3:5 "'decompose' has one arm, 'components(names) => { ... }'" <<'CPP'
law otherArm(@Fn<@Z,@Prop> P,@Fn<@Z,@Prop> Q,@Z a) expects(h : P(a) && Q(a)) proves(Q(a))
{
    decompose h {
        alternative<0> => { exact h; }
    }
}
CPP

# SCHEMA-078. A definition of a function is applied to as many arguments
# as it takes.
refuse arity 4:5 "the definition 'f' is applied to arguments that it does not take" <<'CPP'
law arity(@Z a,@Fn<@Z,@Prop> P) expects(h : P(a)) proves(P(a))
{
    let f : @Fn<@Z,@Z> = lambda(@Z x){ x };
    let k : P(f(a, a)) = h;
    exact h;
}
CPP

# SCHEMA-075. The goal a body leaves open is the body's: its refusal stands
# at the Law, or at the binding whose body leaves it, never at the last
# statement, which was accepted.
refuse lawOpen 1:5 "typed Law is not proven for the goal that the body leaves open" <<'CPP'
law lawOpen(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T a) expects(h : P(a)) proves(Q(a))
{
    let k : P(a) = h;
}
CPP
refuse bindingOpen 3:5 "typed Law is not proven for the goal that the body leaves open" <<'CPP'
law bindingOpen(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T a) expects(h : P(a)) proves(P(a))
{
    let k : P(a) ==> Q(a) = {
        assume g : P(a);
    }
    exact h;
}
CPP
