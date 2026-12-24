#!/usr/bin/env bash
# SPEC: SCHEMA-074 SCHEMA-077 PROOF-016 PROOF-018
# A proof binding in the body of a mathematical Law states what its evidence
# establishes. The reader computes that proposition; refusals name the cause.
set -euo pipefail
cppl=$1
recheck=$5
mkdir -p "$3"
cd "$(mktemp -d "$3/bindings.XXXXXXXX")"

# SCHEMA-077. `across` keeps a quantified fact, introduces a variable of the
# goal behind it and takes the fact at another term: the variable that the fact
# quantifies is not the one introduced.
cat > bindings.cpp <<'CPP'
law first(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T x) expects(forall(T a){P(a)==>Q(a)},P(x)) proves(Q(x));
law second(@Type T,@Fn<T,@Prop> Q,@Fn<T,@Prop> R,T x) expects(forall(T a){Q(a)==>R(a)},Q(x)) proves(R(x));
law both(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,@Fn<T,@Prop> R,T x)
    expects(forall(T a){P(a)==>Q(a)},forall(T a){Q(a)==>R(a)},P(x)) proves(R(x))
{
    let h = first(P,Q,x);
    exact second(Q,R,x);
}
law chain(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,@Fn<T,@Prop> R)
    expects(pq : forall(T a){P(a)==>Q(a)},qr : forall(T a){Q(a)==>R(a)})
    proves(forall(T a){P(a)==>R(a)})
{
    assume hp : P(a);
    let step = pq(a);
    let hq : Q(a) = { exact step; }
    let last = qr(a);
}
law cancel(@Type T,@Fn<T,T,T> op,@Fn<T,T> inv,T e,T a,T b,T c)
    expects(assoc : forall(T x,T y,T z){op(op(x,y),z)==op(x,op(y,z))},
            lid : forall(T x){op(e,x)==x},linv : forall(T x){op(inv(x),x)==e},h : op(a,b)==op(a,c))
    proves(b==c)
{
    let s1 : op(inv(a),op(a,b))==op(inv(a),op(a,c)) = { }
    let s2 = assoc(inv(a),a,b);
    let s3 = assoc(inv(a),a,c);
    let s4 = linv(a);
    let s5 = lid(b);
    let s6 = lid(c);
    let s7 : op(op(inv(a),a),b)==op(e,b) = { }
    let s8 : op(op(inv(a),a),c)==op(e,c) = { }
}
law whole(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q) expects(pq : forall(T a){P(a)==>Q(a)})
    proves(forall(T b){P(b) ==> Q(b)})
{
    let kept = pq;
    assume hb : P(b);
    exact kept(b);
}
law late(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T c) expects(pq : forall(T a){P(a)==>Q(a)},pc : P(c))
    proves(forall(T b){P(b) ==> Q(c)})
{
    let step = pq(c);
    assume hb : P(b);
    exact step;
}
law across(@Type T,@Prop G,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T c) expects(pq : forall(T a){P(a)==>Q(a)},pc : P(c))
    proves(G ==> forall(T b){P(b) ==> Q(c)})
{
    let kept = pq;
    assume g : G;
    assume hb : P(b);
    exact kept(c);
}
law lookup(@N i,@Seq<@Z> s,@Z x) expects(h : i<size(s),at(s,i,h)==x) proves(x==at(s,i,h));
law read(@Seq<@Z> s,@Z x,@N i) expects(k : i<size(s),e : at(s,i,k)==x) proves(x==at(s,i,k))
{
    let p = lookup(i,s,x);
    exact p;
}
law pick(@Seq<@Z> s,@N i,@Z d,@Z x) expects(branch(i<size(s),h,at(s,i,h),d)==x)
    proves(x==branch(i<size(s),h,at(s,i,h),d));
law chosen(@Seq<@Z> t,@N j,@Z d,@Z x) expects(branch(j<size(t),g,at(t,j,g),d)==x)
    proves(x==branch(j<size(t),g,at(t,j,g),d))
{
    let p = pick(t,j,d,x);
    exact p;
}
@def twice(@Type T,@Fn<T,T> f,T x) : T = f(f(x));
law unfolded(@Type T,@Fn<T,T> f,T x) expects(fix : forall(T a){twice(T,f,a)==a}) proves(f(f(x))==x)
{
    let p = fix(x);
    exact p;
}
@def stable(@Type T,@Fn<T,@N> f) : @Prop = forall(T a){f(a)==f(a)};
law measured() proves(stable(@Seq<@Z>,lambda(@Seq<@Z> a){size(a)}))
{
    let r : forall(@Seq<@Z> a){size(a)==size(a)} = { }
}
law instance(@Fn<@Z,@Z> i) expects(e : forall(@Z a){i(a)==a}) proves(stable(@Seq<@Z>,lambda(@Seq<@Z> a){size(a)}))
{
    let p = measured();
    exact p;
}
law closed(@Fn<@Z,@Z> i) expects(e : forall(@Z a){i(a)==a}) proves(stable(@Seq<@Z>,lambda(@Seq<@Z> a){size(a)}))
{
    exact measured;
}
CPP

for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only bindings.cpp --cppl-emit-evidence=bindings.$std.ev
    "$recheck" bindings.$std.ev > report.$std
    grep -Fq '47 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 47 obligations,' \
        report.$std
done
cmp bindings.c++17.ev bindings.c++20.ev
cmp bindings.c++20.ev bindings.c++23.ev

# The inferred binding is the claim of the binding that writes the same
# proposition: byte for byte the same certificate.
written() {
    mkdir -p "$1"
    cat > "$1/law.cpp"
    (cd "$1" && "$cppl" -std=c++20 -fsyntax-only law.cpp --cppl-emit-evidence=law.ev)
    "$recheck" "$1/law.ev" > "$1/report"
    grep -Fq ' proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of ' "$1/report"
}
written stated <<'CPP'
law lookup(@N i,@Seq<@Z> s,@Z x) expects(h : i<size(s),at(s,i,h)==x) proves(x==at(s,i,h));
law read(@Seq<@Z> s,@Z x,@N i,@Fn<@Z,@Prop> P) expects(k : i<size(s),e : at(s,i,k)==x,all : forall(@Z a){P(a)})
    proves(x==at(s,i,k) && P(x))
{
    let p : x==at(s,i,k) = lookup(i,s,x);
    let q : P(x) = all(x);
}
CPP
written inferred <<'CPP'
law lookup(@N i,@Seq<@Z> s,@Z x) expects(h : i<size(s),at(s,i,h)==x) proves(x==at(s,i,h));
law read(@Seq<@Z> s,@Z x,@N i,@Fn<@Z,@Prop> P) expects(k : i<size(s),e : at(s,i,k)==x,all : forall(@Z a){P(a)})
    proves(x==at(s,i,k) && P(x))
{
    let p = lookup(i,s,x);
    let q = all(x);
}
CPP
cmp stated/law.ev inferred/law.ev

# SCHEMA-076. A read under the guard of an implication, a conjunction or a
# disjunction names that guard, as the reader resolves it.
cat > guards.cpp <<'CPP'
law implied(@Seq<@Z> s,@N i,@Z x) expects(e : forall(@N j){j < size(s) ==> at(s,j) == x})
    proves(i < size(s) ==> s[i] == x);
law useImplied(@Seq<@Z> t,@N k,@Z y) expects(all : forall(@N j){j < size(t) ==> at(t,j) == y})
    proves(k < size(t) ==> t[k] == y)
{
    let p = implied(t,k,y);
    exact p;
}
law joined(@Seq<@Z> s,@N i,@Z x) expects(e : x == x) proves(i < size(s) && s[i] == x ==> x == s[i]);
law useJoined(@Seq<@Z> t,@N k,@Z y) expects(e : y == y) proves(k < size(t) && t[k] == y ==> y == t[k])
{
    let p = joined(t,k,y);
}
law either(@Seq<@Z> s,@N i,@Z x) expects(e : forall(@N j){!(j < size(s)) || at(s,j) == x})
    proves(!(i < size(s)) || s[i] == x);
law useEither(@Seq<@Z> t,@N k,@Z y) expects(all : forall(@N j){!(j < size(t)) || at(t,j) == y})
    proves(!(k < size(t)) || t[k] == y)
{
    let p = either(t,k,y);
    exact p;
}
CPP
for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only guards.cpp --cppl-emit-evidence=guards.$std.ev
    "$recheck" guards.$std.ev > guards.$std
    grep -Fq '12 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 12 obligations,' \
        guards.$std
done
cmp guards.c++17.ev guards.c++20.ev
cmp guards.c++20.ev guards.c++23.ev
written guardStated <<'CPP'
law implied(@Seq<@Z> s,@N i,@Z x) expects(e : forall(@N j){j < size(s) ==> at(s,j) == x})
    proves(i < size(s) ==> s[i] == x);
law use(@Seq<@Z> t,@N k,@Z y) expects(all : forall(@N j){j < size(t) ==> at(t,j) == y}) proves(k < size(t) ==> t[k] == y)
{
    let p : k < size(t) ==> t[k] == y = implied(t,k,y);
    exact p;
}
CPP
written guardInferred <<'CPP'
law implied(@Seq<@Z> s,@N i,@Z x) expects(e : forall(@N j){j < size(s) ==> at(s,j) == x})
    proves(i < size(s) ==> s[i] == x);
law use(@Seq<@Z> t,@N k,@Z y) expects(all : forall(@N j){j < size(t) ==> at(t,j) == y}) proves(k < size(t) ==> t[k] == y)
{
    let p = implied(t,k,y);
    exact p;
}
CPP
cmp guardStated/law.ev guardInferred/law.ev
grep -Fq 'guard_witness' guardInferred/law.ev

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
refuse unknown "'nothing' is neither a fact in scope nor an earlier Law" <<'CPP'
law unknown(@Type T,@Fn<T,@Prop> P,T x) expects(h : forall(T a){P(a)}) proves(P(x))
{
    let p = nothing(x);
    exact p;
}
CPP
refuse many "more arguments than this fact quantifies" <<'CPP'
law many(@Type T,@Fn<T,@Prop> P,T x) expects(h : forall(T a){P(a)}) proves(P(x))
{
    let p = h(x,x);
    exact p;
}
CPP
refuse plain "this fact is not universally quantified and takes no arguments" <<'CPP'
law plain(@Type T,@Fn<T,@Prop> P,T x) expects(h : P(x)) proves(P(x))
{
    let p = h(x);
    exact p;
}
CPP
refuse domain "an argument is not of the domain that the fact quantifies" <<'CPP'
law domain(@Type T,@Type U,@Fn<T,@Prop> P,T x,U y) expects(h : forall(T a){P(a)}) proves(P(x))
{
    let p = h(y);
    exact h(x);
}
CPP
refuse unnamed "reads an element under a condition that no named fact in scope states" <<'CPP'
law lookup(@N i,@Seq<@Z> s,@Z x) expects(h : i<size(s),at(s,i,h)==x) proves(x==at(s,i,h));
law unnamed(@Seq<@Z> s,@Z x,@N i) expects(i<size(s),e : x==x) proves(true)
{
    let p = lookup(i,s,x);
}
CPP
refuse owed "typed Law is not proven" <<'CPP'
law first(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T x) expects(forall(T a){P(a)==>Q(a)},P(x)) proves(Q(x));
law owed(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T x) expects(forall(T a){P(a)==>Q(a)}) proves(Q(x))
{
    let h = first(P,Q,x);
    exact h;
}
CPP
refuse body "a binding proved by a body states the proposition it proves" <<'CPP'
law body(@Prop A) expects(a : A) proves(A)
{
    let p = { exact a; }
    exact p;
}
CPP
refuse other "the evidence states another proposition than the goal" <<'CPP'
law other(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T x) expects(h : forall(T a){P(a)}) proves(Q(x))
{
    let p = h(x);
    exact p;
}
CPP
