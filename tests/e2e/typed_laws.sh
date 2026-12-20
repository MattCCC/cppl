#!/usr/bin/env bash
# SPEC: SCHEMA-001 SCHEMA-002 SCHEMA-004 SCHEMA-008 SCHEMA-066 SCHEMA-067 SCHEMA-068
set -euo pipefail
cppl=$1
recheck=$5
mkdir -p "$3"
cd "$(mktemp -d "$3/typed.XXXXXXXX")"

cat > claims.cpp <<'CPP'
law binary_congruence(@Type A, @Type B, @Fn<A,A,B> f, A x, A y, A z)
    expects (x == y) proves (f(x,z) == f(y,z));

law binary_reordered(@Type T, @Type U, @Fn<T,T,U> op, T z, T x, T y)
    expects (x == y) proves (op(x,z) == op(y,z))
{ exact binary_congruence(op,x,y,z); }

law prop_compose(@Prop P, @Prop Q, @Prop R)
    expects ((P ==> Q) && (Q ==> R)) proves (P ==> R);

int main() { return 0; }
CPP

"$cppl" -std=c++20 claims.cpp --cppl-emit-evidence=one.ev --cppl-emit-projection=erased.ii -o claims
./claims
"$4" -std=c++20 -x c++-cpp-output erased.ii -o native
./native
if grep -Eq 'binary_congruence|binary_reordered|prop_compose|schemaV' erased.ii; then exit 1; fi
"$cppl" -std=c++20 claims.cpp --cppl-emit-evidence=two.ev -o claims
cmp one.ev two.ev
"$recheck" one.ev > report
grep -Fq '3 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 3 obligations,' report
test "$(grep -c '^PROVEN obligation typed:' report)" = 3
first=$(sed -n '1s/^PROVEN obligation typed:\([0-9a-f]*\):.*/\1/p' report)
test "${#first}" = 64
grep -Fq "(forall_elim 0 (d$first 0) (ref 2) (ref 4) (ref 5) (ref 3))" one.ev
test "$(grep -c '(forall_elim ' one.ev)" = 1

mutate() {
    sed "$1" one.ev > bad.ev
    if cmp -s one.ev bad.ev || "$recheck" bad.ev > bad.log 2>&1; then
        echo "accepted or ineffective typed mutation $1" >&2
        exit 1
    fi
}
mutate '1s/evidence 2/evidence 1/'
mutate '6s/schema1/schema9/'
mutate '6s/(typed_law [0-9]*:/(typed_law 1:/'
mutate '6s/(rigid 1)/(rigid 0)/'
mutate '6s/(call 2/(call 5/'
mutate '6s/(hyp 0)/(hyp 1)/'
mutate '6s/(var 1)/(var 0)/'
mutate '6s/(given 0/(given 1/'
mutate '6s/(ref 3)/(ref 9)/'
mutate '6d'
mutate '7s/(forall_elim 0/(forall_elim 1/'
mutate '7s/(ref 4) (ref 5) (ref 3)))/(ref 5) (ref 4) (ref 3)))/'
mutate '8s/(prop 0)/(sort 0)/'
mutate '8s/(imp 0/(and 0/'

refuse() {
    local reason=$1
    cat > bad.cpp
    cp one.ev stale.ev
    if "$cppl" -std=c++20 -fsyntax-only bad.cpp --cppl-emit-evidence=stale.ev > error 2>&1 ||
        test -s stale.ev || ! grep -Fq "$reason" error; then
        cat error >&2
        exit 1
    fi
}
refuse kernel-rejection <<'CPP'
law invalid_identity(@Type T, @Fn<T,T> f, T x) proves (f(x) == x);
CPP
refuse kernel-rejection <<'CPP'
law undecided(@Prop P) proves (P || !P);
CPP
refuse kernel-rejection <<'CPP'
law wrong(@Type T, @Fn<T,T,T> f, T x, T y) proves (f(x,y) == f(y,x));
CPP
refuse kernel-rejection <<'CPP'
law injective(@Type T, @Fn<T,T> f, T x, T y) expects(f(x)==f(y)) proves(x==y);
CPP
refuse kernel-rejection <<'CPP'
law wrong_head(@Type T, @Fn<T,T> f, @Fn<T,T> g, T x) proves (f(x)==g(x));
CPP
refuse kernel-rejection <<'CPP'
law wrong_tail(@Type T, @Fn<T,T,T> f, T x, T y) proves (f(x,x)==f(x,y));
CPP
refuse 'instantiated result' <<'CPP'
law binary_congruence(@Type A, @Type B, @Fn<A,A,B> f, A x, A y, A z)
    expects (x == y) proves (f(x,z) == f(y,z));

law binary_reordered(@Type T, @Type U, @Fn<T,T,U> op, T z, T x, T y)
    expects (x == y) proves (op(x,z) == op(y,z))
{ exact binary_congruence(op,y,x,z); }

CPP
refuse 'typed Law is not proven' <<'CPP'
law prior(@Prop P) expects (P) proves(P);
law missing(@Prop Q) proves(Q) { exact prior; }
CPP
refuse 'different types' <<'CPP'
law different(@Type A, @Type B, A x, B y) proves(x==y);
CPP
refuse 'arity mismatch' <<'CPP'
law arity(@Type A, @Fn<A,A,A> op, A x) proves (op(x)==x);
CPP
cat > more.cpp <<'CPP'
law nested(@Type T,@Fn<T,T,T> f,@Fn<T,T> g,T x,T y) expects(x==y) proves(g(f(x,y))==g(f(y,y)));
law pred(@Type T,@Fn<T,@Prop> p,T x) expects(p(x)) proves(p(x));
law binding(@Type T,@Fn<T,T> f) proves(forall (T x,T y) { x==y ==> f(x)==f(y) });
law apply_function(@Type T,@Fn<@Fn<T,T>,T,T> g,@Fn<T,T> f,T x,T y) expects(x==y) proves(g(f,x)==g(f,y));
law other(@Type A,@Type B,@Fn<A,B> f,A x,A y) expects(x==y) proves(f(x)==f(y));
law renamed(@Type T,@Type R,@Fn<T,R> g,T a,T b) expects(a==b) proves(g(a)==g(b));
law same(@Type A,@Fn<A,A> f,A x,A y) expects(x==y) proves(f(x)==f(y));
CPP
"$cppl" -std=c++23 -fsyntax-only more.cpp --cppl-emit-evidence=more.ev
"$recheck" more.ev > more.log
grep -Fq '7 proven assumption-free' more.log
test "$(awk 'NR==5 {print $3}' more.log)" = "$(awk 'NR==6 {print $3}' more.log)"
test "$(awk 'NR==5 {print $3}' more.log)" != "$(awk 'NR==7 {print $3}' more.log)"
