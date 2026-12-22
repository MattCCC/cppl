#!/usr/bin/env bash
# SPEC: SCHEMA-078 PROOF-019
# `let s : D = init;` in the body of a mathematical Law names a term. Later
# statements read the name as the term; the certificate is the one of the Law
# written with the term in place.
set -euo pipefail
cppl=$1
recheck=$5
mkdir -p "$3"
cd "$(mktemp -d "$3/values.XXXXXXXX")"

proven() {
    local name=$1
    cat > "$name.cpp"
    for std in c++17 c++20 c++23; do
        "$cppl" -std=$std -fsyntax-only "$name.cpp" --cppl-emit-evidence="$name.$std.ev"
        "$recheck" "$name.$std.ev" > "$name.report.$std"
        grep -Fq ' proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of ' \
            "$name.report.$std"
    done
    cmp "$name.c++17.ev" "$name.c++20.ev"
    cmp "$name.c++20.ev" "$name.c++23.ev"
}

# The name is the term: at an argument, in a written proposition, in another
# binding, under a binder of the same name as a variable of the term, as an
# applied function, at a type parameter, a type former, `bool` and a family.
proven named <<'CPP'
law named(@Type T,@Fn<T,T,T> op,T a,T b) expects(idem : forall(T x){op(x,x)==x})
    proves(op(op(a,b),op(a,b))==op(a,b))
{
    let s : T = op(a,b);
    exact idem(s);
}
law nested(@Type T,@Fn<T,T,T> op,T a,T b) expects(idem : forall(T x){op(x,x)==x})
    proves(op(op(op(a,b),op(a,b)),op(op(a,b),op(a,b)))==op(a,b))
{
    let s : T = op(a,b);
    let t : T = op(s,s);
    let inner : t==s = idem(s);
    let outer = idem(t);
}
law avoid(@Type T,@Fn<T,T,@Prop> R,T a) expects(all : forall(T x,T y){R(x,y)}) proves(forall(T b){R(b,a)})
{
    let s : T = a;
    let every : forall(T a){R(a,s)} = { }
    exact every(b);
}
law applied(@Type T,@Fn<T,T> f,T a) expects(fix : forall(T x){f(f(x))==x}) proves(f(f(f(f(a))))==a)
{
    let twice : @Fn<T,T> = lambda(T x){f(f(x))};
    let once : twice(twice(a))==twice(a) = fix(twice(a));
    let last = fix(a);
}
law formers(@Seq<@Z> xs,@N i,bool c) expects(k : i<size(xs)) proves(at(xs,i,k)==at(xs,i,k) && (c==c))
{
    let n : @N = i;
    let ys : @Seq<@Z> = xs;
    let d : bool = c;
    let same : at(ys,n,k)==at(xs,i,k) = { }
    let flag : d==c = { }
}
law fiber(@Family<@N> F,@N n,F(n) x,@Fn<F(n),@Prop> P) expects(all : forall(F(n) y){P(y)}) proves(P(x))
{
    let v : F(n) = x;
    exact all(v);
}
law stays(@Prop A) expects(a : A) proves(A)
{
    let kept : A = a;
    exact kept;
}
law inside(@Type T,@Fn<T,@Prop> P,@Fn<T,T> f) expects(all : forall(T x){P(f(x))}) proves(forall(T b){P(f(b))})
{
    let image : T = f(b);
    let shown : P(image) = all(b);
    exact shown;
}
CPP

# The Law written with the term in place has the same certificate, byte for
# byte: the binding leaves nothing in the evidence.
written() {
    mkdir -p "$1"
    cat > "$1/law.cpp"
    (cd "$1" && "$cppl" -std=c++20 -fsyntax-only law.cpp --cppl-emit-evidence=law.ev)
    "$recheck" "$1/law.ev" > "$1/report"
    grep -Fq ' proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of ' "$1/report"
}
written bound <<'CPP'
law bound(@Type T,@Fn<T,T,T> op,T a,T b) expects(idem : forall(T x){op(x,x)==x})
    proves(op(op(a,b),op(a,b))==op(a,b))
{   let s : T = op(a,b);
    let step : op(s,s)==s = idem(s);
    exact step;
}
CPP
written plain <<'CPP'
law bound(@Type T,@Fn<T,T,T> op,T a,T b) expects(idem : forall(T x){op(x,x)==x})
    proves(op(op(a,b),op(a,b))==op(a,b))
{
    let step : op(op(a,b),op(a,b))==op(a,b) = idem(op(a,b));
    exact step;
}
CPP
cmp bound/law.ev plain/law.ev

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
refuse mistyped "the initializer of 's' is not of the type written" <<'CPP'
law mistyped(@Type T,@Type U,T a,U b) expects(e : a==a) proves(a==a)
{
    let s : U = a;
    exact e;
}
CPP
refuse rebound "the name 'a' is already bound in this proof" <<'CPP'
law rebound(@Type T,T a,T b) expects(e : a==a) proves(a==a)
{
    let a : T = b;
    exact e;
}
CPP
refuse twice "the name 's' is already bound in this proof" <<'CPP'
law twice(@Type T,T a,T b) expects(e : a==a) proves(a==a)
{
    let s : T = a;
    let s : T = b;
    exact e;
}
CPP
refuse proved "a body proves a proposition, and 's' is declared of a type" <<'CPP'
law proved(@Type T,T a) expects(e : a==a) proves(a==a)
{
    let s : T = { exact e; }
    exact e;
}
CPP
refuse scoped "unknown typed Law binder" <<'CPP'
law scoped(@Type T,@Fn<T,@Prop> P,T a) expects(all : forall(T x){P(x)}) proves(P(a))
{
    let inner : P(a) = { let s : T = a; exact all(s); }
    exact all(s);
}
CPP
refuse itself "unknown typed Law binder" <<'CPP'
law itself(@Type T,@Fn<T,T> f,T a) expects(e : a==a) proves(a==a)
{
    let s : T = f(s);
    exact e;
}
CPP
