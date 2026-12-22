#!/usr/bin/env bash
# SPEC: SCHEMA-079 SCHEMA-080 SCHEMA-081 SCHEMA-082 SCHEMA-083 SCHEMA-084 SCHEMA-075 PROOF-011 PROOF-016
# SPEC: CASE-004 CASE-006 CASE-013 CASE-015
# `contradiction`, `rewrite`, `cases` and `decompose` in the body of a
# mathematical Law. Each is a cut over claims the kernel proves; the reader
# checks every step again. Refusals name the cause.
set -euo pipefail
cppl=$1
recheck=$5
mkdir -p "$3"
cd "$(mktemp -d "$3/statements.XXXXXXXX")"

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

# SCHEMA-079. The evidence and the premises in force contradict each other:
# a fact, a fact at terms, an earlier Law at arguments, under any goal.
proven contradiction 17 <<'CPP'
law absurd(@Type T,@Fn<T,@Prop> P,T x) expects(h : P(x),n : !P(x)) proves(forall(T y){P(y)})
{
    contradiction n;
}
law below(@N x,@Fn<@N,@Prop> P) expects(h : x < @N(0)) proves(P(x))
{
    contradiction h;
}
law clash(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T x) expects(all : forall(T a){P(a) ==> !Q(a)},p : P(x),q : Q(x))
    proves(x == x && P(x))
{
    contradiction all(x);
}
law never(@Type T,@Fn<T,@Prop> P,T x) expects(n : !P(x)) proves(!P(x));
law earlier(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> G,T x) expects(n : !P(x),p : P(x)) proves(G(x))
{
    contradiction never(P,x);
}
CPP

# SCHEMA-080, SCHEMA-081. The goal with the equation applied left to right,
# under antecedents, negations, disjunctions and quantifiers; a fact at
# terms; a function; two rewrites in turn.
proven rewrite 45 <<'CPP'
law shifted(@Type T,@Fn<T,@Prop> P,@Fn<T,T> f,T a,T b) expects(e : a==b,h : P(f(b))) proves(P(f(a)))
{
    rewrite e;
    exact h;
}
law under(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T a,T b) expects(e : a==b,h : P(b) ==> Q(b)) proves(P(a) ==> Q(a))
{
    rewrite e;
    exact h;
}
law negated(@Type T,@Fn<T,@Prop> P,T a,T b) expects(e : a==b,h : !P(b)) proves(!P(a))
{
    rewrite e;
    exact h;
}
law either(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T a,T b) expects(e : a==b,h : P(b) || Q(b)) proves(P(a) || Q(a))
{
    rewrite e;
    exact h;
}
law every(@Type T,@Fn<T,T,@Prop> R,T a,T b) expects(e : a==b,h : forall(T y){R(b,y) ==> R(y,b)})
    proves(forall(T y){R(a,y) ==> R(y,a)})
{
    rewrite e;
    exact h;
}
law instanced(@Type T,@Fn<T,T> f,@Fn<T,T> g,@Fn<T,@Prop> P,T c) expects(fg : forall(T x){f(x) == g(x)},h : P(g(c)))
    proves(P(f(c)))
{
    rewrite fg(c);
    exact h;
}
law owed(@Type T,@Fn<T,T> f,@Fn<T,@Prop> D,@Fn<T,@Prop> P,T c)
    expects(fix : forall(T x){D(x) ==> f(x) == x},d : D(c),h : P(c)) proves(P(f(c)))
{
    rewrite fix(c);
    exact h;
}
law twice(@Type T,@Fn<T,T,T> op,T a,T b,T c) expects(e : a==b,k : b==c,h : op(c,c)==c) proves(op(a,b)==a)
{
    rewrite e;
    rewrite k;
    exact h;
}
CPP

# SCHEMA-082. A disjunction in scope, at terms: one arm or omission per
# alternative, each with its alternative as an unnamed premise.
proven disjunction 27 <<'CPP'
law split(@Prop A,@Prop B,@Prop G) expects(d : A || B,l : A ==> G,r : B ==> G) proves(G)
{
    cases d {
        alternative<1> => { assume b : B; exact r; }
        alternative<0> => { assume a : A; exact l; }
    }
}
law three(@Type T,@Fn<T,@Prop> A,@Fn<T,@Prop> B,@Fn<T,@Prop> C,@Fn<T,@Prop> G)
    expects(d : forall(T x){A(x) || B(x) || C(x)},a : forall(T x){A(x) ==> G(x)},b : forall(T x){B(x) ==> G(x)},
            n : forall(T x){!C(x)})
    proves(forall(T x){G(x)})
{
    cases d(x) {
        alternative<0> => { }
        alternative<1> => { }
        omit alternative<2> by contradiction n(x);
    }
}
law nested(@Prop A,@Prop B,@Prop C,@Prop G) expects(d : A || B,e : C || G,l : A ==> G,r : B ==> C ==> G) proves(G)
{
    cases d {
        alternative<0> => { exact l; }
        alternative<1> => {
            cases e {
                alternative<0> => { }
                alternative<1> => { }
            }
        }
    }
}
CPP

# SCHEMA-083. A value of an inductive type: one arm per constructor, its
# premise the equation of the value with the constructor; the binder of a
# field names it. A match on the value reduces in each arm.
proven constructors 46 <<'CPP'
@inductive Count { Zero; Succ(Count); }
@inductive Light { Stop; Wait; Go; }
law step(Count c) proves(Succ(c) != Zero);
law apart(Count x) expects(h0 : x != Zero) proves(x == Succ(match(x){Zero=>x,Succ(q)=>q}))
{
    cases x {
        omit Count::Zero by contradiction h0;
        Count::Succ(p) => { assume h : x == Succ(p); exact h; }
    }
}
law viaLaw(Count x) expects(h0 : x != Zero) proves(x != Zero)
{
    cases x {
        Count::Zero => { exact h0; }
        Count::Succ(p) => { assume h : x == Succ(p); rewrite h; exact step(p); }
    }
}
law term(@Fn<Count,Count> f,Count y,@Fn<Count,@Prop> G) expects(z : G(Zero)) proves(G(f(y)) || true)
{
    cases f(y) {
        Count::Zero => { }
        Count::Succ(p) => { }
    }
}
law five(Count c) proves(match(c){Zero=>@N(5),Succ(p)=>@N(5)} == @N(5))
{
    cases c {
        Count::Zero => { assume h : c == Zero; rewrite h; }
        Count::Succ(q) => { assume h : c == Succ(q); rewrite h; }
    }
}
law lights(Light x,@Fn<Light,@Prop> G) expects(a : G(Stop),b : G(Wait),c : G(Go)) proves(G(x))
{
    cases x {
        Light::Go => { assume h : x == Go; rewrite h; exact c; }
        Light::Stop => { }
        Light::Wait => { }
    }
}
CPP

# SCHEMA-084. A conjunction names its conjuncts; an existential binds its
# variables under the names the arm gives, then names the conjuncts of its
# body.
proven components 12 <<'CPP'
law parts(@Prop A,@Prop B,@Prop C) expects(h : A && B && C) proves(C && A)
{
    decompose h {
        components(a, b, c) => { }
    }
}
law witness(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,@Prop G) expects(h : exists(T x){P(x) && Q(x)},k : forall(T y){Q(y) ==> G})
    proves(G)
{
    decompose h {
        components(w, p, q) => { exact k(w); }
    }
}
law swapped(@Type T,@Fn<T,T,@Prop> R,@Prop G) expects(h : exists(T x,T y){R(x,y)},k : forall(T a,T b){R(b,a) ==> G})
    proves(G)
{
    decompose h {
        components(y, x, r) => { exact k(x,y); }
    }
}
CPP

refuse() {
    local name=$1 message=$2
    cat > "$name.cpp"
    if "$cppl" -std=c++20 -fsyntax-only "$name.cpp" --cppl-emit-evidence="$name.ev" 2> "$name.err"; then
        echo "$name was accepted" >&2
        exit 1
    fi
    grep -Fq "$message" "$name.err"
    test ! -e "$name.ev"
}

# CASE-015. Evidence that contradicts nothing leaves the claim unproven.
refuse consistent "typed Law is not proven" <<'CPP'
law consistent(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T x) expects(p : P(x)) proves(Q(x))
{
    contradiction p;
}
CPP
refuse unknown "'nothing' is neither a fact in scope nor an earlier Law" <<'CPP'
law unknown(@Prop A) expects(a : A) proves(A)
{
    contradiction nothing;
}
CPP
refuse after "a statement follows the one that closes the goal" <<'CPP'
law after(@Prop A) expects(a : A,n : !A) proves(A)
{
    contradiction n;
    exact a;
}
CPP
refuse direction "the left side of the equation 'e' does not occur in the goal" <<'CPP'
law direction(@Type T,@Fn<T,@Prop> P,T a,T b) expects(e : a==b,h : P(a)) proves(P(b))
{
    rewrite e;
    exact h;
}
CPP
refuse unequal "'rewrite h' needs an equation, and it states none" <<'CPP'
law unequal(@Prop A) expects(h : A) proves(A)
{
    rewrite h;
    exact h;
}
CPP
refuse prior "'rewrite' uses an equation in scope or an earlier Law, and 'same' is neither" <<'CPP'
law prior(@Type T,@Fn<T,@Prop> P,T a) expects(h : P(a)) proves(P(a))
{
    rewrite same(a);
    exact h;
}
CPP
refuse inferred "'rewrite' reads the proposition of 'k' as written, and 'k' states an inferred one" <<'CPP'
law every(@Type T,T a) proves(forall(T y){ y == y });
law inferred(@Type T,@Fn<T,@Prop> P,T a) expects(h : P(a)) proves(P(a))
{
    let k = every(a);
    rewrite k;
    exact h;
}
CPP
refuse rest "typed Law is not proven" <<'CPP'
law rest(@Type T,@Fn<T,@Prop> P,T a,T b) expects(e : a==b) proves(P(a))
{
    rewrite e;
}
CPP
refuse missing "the case 'alternative<1>' has neither an arm nor an omission" <<'CPP'
law missing(@Prop A,@Prop B,@Prop G) expects(d : A || B,l : A ==> G) proves(G)
{
    cases d {
        alternative<0> => { exact l; }
    }
}
CPP
refuse twice "the case 'alternative<0>' is covered twice" <<'CPP'
law twice(@Prop A,@Prop B,@Prop G) expects(d : A || B,l : A ==> G,r : B ==> G) proves(G)
{
    cases d {
        alternative<0> => { exact l; }
        alternative<0> => { exact l; }
        alternative<1> => { exact r; }
    }
}
CPP
refuse beyond "'alternative<2>' is not a case of 'd'" <<'CPP'
law beyond(@Prop A,@Prop B,@Prop G) expects(d : A || B,l : A ==> G,r : B ==> G) proves(G)
{
    cases d {
        alternative<0> => { exact l; }
        alternative<1> => { exact r; }
        alternative<2> => { exact r; }
    }
}
CPP
refuse single "'cases d' splits a disjunction, and 'd' states none" <<'CPP'
law single(@Prop A,@Prop G) expects(d : A,l : A ==> G) proves(G)
{
    cases d {
        alternative<0> => { exact l; }
    }
}
CPP
refuse scalar "'cases' splits a disjunction in scope or a value of an inductive type, and 'n' is neither" <<'CPP'
law scalar(@N n) expects(e : n == n) proves(n == n)
{
    cases n {
        alternative<0> => { }
    }
}
CPP
refuse arity "the case 'Count::Succ' binds one name" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law arity(Count c) proves(c == c)
{
    cases c {
        Count::Zero => { }
        Count::Succ => { }
    }
}
CPP
refuse nullary "the case 'Count::Zero' binds no name" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law nullary(Count c) proves(c == c)
{
    cases c {
        Count::Zero(z) => { }
        Count::Succ(p) => { }
    }
}
CPP
refuse bound "the name 'c' is already bound in this proof" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law bound(Count c) proves(c == c)
{
    cases c {
        Count::Zero => { }
        Count::Succ(c) => { }
    }
}
CPP
refuse closing "a statement follows the one that closes the goal" <<'CPP'
law closing(@Prop A,@Prop B,@Prop G) expects(d : A || B,l : A ==> G,r : B ==> G) proves(G)
{
    cases d {
        alternative<0> => { exact l; }
        alternative<1> => { exact r; }
    }
    exact l;
}
CPP
refuse omitted "typed Law is not proven" <<'CPP'
law omitted(@Prop A,@Prop B,@Prop G) expects(d : A || B,l : A ==> G,b : B) proves(G)
{
    cases d {
        alternative<0> => { exact l; }
        omit alternative<1> by contradiction b;
    }
}
CPP
refuse absent "'decompose' takes apart a fact in scope, and 'q' is none" <<'CPP'
law absent(@Prop A,@Prop B) expects(h : A && B) proves(A)
{
    decompose q {
        components(a, b) => { exact a; }
    }
}
CPP
refuse count "'components' names the 2 parts of 'h': its variables, then its conjuncts" <<'CPP'
law count(@Prop A,@Prop B) expects(h : A && B) proves(A)
{
    decompose h {
        components(a) => { exact a; }
    }
}
CPP
refuse whole "'decompose h' takes apart a conjunction or an existential, and it states neither" <<'CPP'
law whole(@Prop A,@Prop B) expects(h : A || B) proves(A || B)
{
    decompose h {
        components(a) => { }
    }
}
CPP
refuse taken "the name 'h' is already bound in this proof" <<'CPP'
law taken(@Prop A,@Prop B) expects(h : A && B) proves(A)
{
    decompose h {
        components(h, b) => { }
    }
}
CPP
