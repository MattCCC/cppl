#!/usr/bin/env bash
# SPEC: SCHEMA-001 SCHEMA-002 SCHEMA-004 SCHEMA-008 SCHEMA-066 SCHEMA-067 SCHEMA-068
set -euo pipefail
cppl=$1
recheck=$5
support=$(cd "$(dirname "$0")/../support" && pwd)
fixtures=$2/negative/typed_laws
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

# TU-004, LAW-007. The consuming unit re-states both typed claims and
# supplies its own application. Interface text is never proof authority.
# The units are written out in fixtures/negative/typed_laws. provider.cpp
# states the first two Laws of claims.cpp. consumer.cpp restates them, the
# first under another name, and adds a Law of its own. changed.cpp states
# both with another premise and conclusion, and hidden.cpp states them in an
# unnamed namespace: neither takes anything from the interface.
cp "$fixtures/provider.cpp" "$fixtures/consumer.cpp" "$fixtures/changed.cpp" "$fixtures/hidden.cpp" .
"$cppl" -std=c++20 -c provider.cpp -o provider.o --cppl-emit-interface=provider.cppli
test "$(grep -c '^law ' provider.cppli)" = 2
"$cppl" -std=c++20 -c consumer.cpp -o consumer.o --cppl-import-interface=provider.cppli \
    --cppl-emit-evidence=consumer.ev
"$recheck" consumer.ev > consumer.log
grep -Fq '3 proven assumption-free' consumer.log
test "$(grep -c 'typed Law imported from .*provider.cppli' consumer.ev)" = 2
second=$(sed -n '2s/^PROVEN obligation typed:\([0-9a-f]*\):.*/\1/p' consumer.log)
test "${#second}" = 64
grep -Fq "(forall_elim 1 (d$second 0)" consumer.ev
"$cppl" -std=c++20 -c changed.cpp -o changed.o --cppl-import-interface=provider.cppli \
    --cppl-emit-evidence=changed.ev
"$recheck" changed.ev | grep -F '2 proven assumption-free'
if grep -Fq 'typed Law imported from' changed.ev; then exit 1; fi
"$cppl" -std=c++20 -c hidden.cpp -o hidden.o --cppl-emit-interface=hidden.cppli \
    --cppl-import-interface=provider.cppli --cppl-emit-evidence=hidden.ev
if grep -q '^law ' hidden.cppli || grep -Fq 'typed Law imported from' hidden.ev; then exit 1; fi

# Recompute the public checksum after editing a well-formed record.
bad_interface() {
    sed '$d' provider.cppli > original
    sed "/^evidence /$1" original > body
    if cmp -s original body; then exit 1; fi
    if command -v sha256sum >/dev/null; then
        hash=$(sha256sum < body)
    else
        hash=$(shasum -a 256 < body)
    fi
    { cat body; echo "checksum ${hash%% *}"; } > damaged.cppli
    if "$cppl" -std=c++20 -c consumer.cpp -o damaged.o --cppl-import-interface=damaged.cppli \
        --cppl-emit-evidence=damaged.ev > error 2>&1 || test -e damaged.o || test -s damaged.ev ||
        ! grep -Fq "$2" error; then
        cat error >&2
        exit 1
    fi
}
bad_interface 's/(rigid%201)/(rigid%200)/' 'typed Law interface does not match local declaration'
bad_interface 's/(forall_elim%200/(forall_elim%201/' 'typed Law interface does not match local declaration'
bad_interface 's/(hyp%200)/(hyp%201)/' 'kernel-rejection'

# A differential mismatch (70), signal or tool error cannot count as a refusal.
reject_artifact() {
    local status=0
    "$recheck" "$2" > "$3" 2>&1 || status=$?
    if cmp -s "$1" "$2" || test "$status" != 1 || grep -q '^PROVEN ' "$3"; then
        cat "$3" >&2
        exit 1
    fi
}

mutate() {
    local status=0
    sed "$1" one.ev > bad.ev
    "$recheck" bad.ev > bad.log 2>&1 || status=$?
    if cmp -s one.ev bad.ev || test "$status" != 1; then
        cat bad.log >&2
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
# varied BASE NAME LINE...: the unit NAME.cpp written out in
# fixtures/negative/typed_laws is the unit BASE except for the LINEs, each as
# `diff` prints it: `< ` before a line of BASE, `> ` before a line of NAME.cpp.
varied() {
    local base=$1 name=$2
    shift 2
    if [[ $(diff "$base" "$fixtures/$name.cpp" | grep '^[<>]') != "$(printf '%s\n' "$@")" ]]; then
        echo "$fixtures/$name.cpp is not $base with these lines changed:" >&2
        printf '%s\n' "$@" >&2
        exit 1
    fi
}
# SCHEMA-004,067. Substitutions are simultaneous at each edge.
cat > logical.cpp <<'CPP'
law detach(@Prop P,@Prop Q) expects(P ==> Q,P) proves(Q);
law reorder(@Prop A,@Prop B) expects(B,B ==> A) proves(A) { exact detach(B,A); }
law nested(@Prop X,@Prop Y,@Prop Z)
    expects(X && Y,(X && Y) ==> (Z || X)) proves(Z || X)
    { exact reorder(Z || X,X && Y); }
law constant(@Prop P,@Prop Q) proves(P ==> P);
law compound(@Prop P,@Prop Q) proves((Q && P) ==> (Q && P))
    { exact constant(Q && P,P); }
CPP
"$cppl" -std=c++20 -fsyntax-only logical.cpp --cppl-emit-evidence=logical.ev
"$recheck" logical.ev > logical.log
grep -Fq '5 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 5 obligations' logical.log
test "$(grep -c '(forall_elim ' logical.ev)" = 3
grep -Fq '(forall_elim 1 ' logical.ev
grep -Fq '(forall_elim 3 ' logical.ev
sed 's/(forall_elim 1 /(forall_elim 2 /' logical.ev > logical-cycle.ev
reject_artifact logical.ev logical-cycle.ev logical-cycle.log
refuse 'instantiated result' <<'CPP'
law detach(@Prop P,@Prop Q) expects(P ==> Q,P) proves(Q);
law wrong(@Prop A,@Prop B) expects(B,B ==> A) proves(A) { exact detach(A,B); }
CPP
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

# SCHEMA-003, SCHEMA-020, SCHEMA-021. No level is a term or a proof.
cat > levels.cpp <<'CPP'
law lifted(@Level u, @Type<u+1> T, T x) proves (x==x);
law forward(@Level v, @Type<v+1> S, S y) proves (y==y) { exact lifted(v,y); }
law numeral(@Type<3> T, T x) proves (x==x) { exact lifted(2,x); }
law static_argument(@Level n, @Type<n+1> U) proves (true);
law successor(@Level u) proves (true) { exact static_argument(u,@Type<u>); }
law last(@Type<254+1> T, T x) proves (x==x) { exact lifted(254,x); }
CPP
"$cppl" -std=c++20 -fsyntax-only levels.cpp --cppl-emit-evidence=levels.ev
"$recheck" levels.ev > levels.log
grep -Fq '6 proven assumption-free' levels.log
test "$(grep -c '(forall_elim ' levels.ev)" = 4
grep -Fq '(sort 1 (base 0))' levels.ev
grep -Fq '(numeral 2)' levels.ev
refuse 'expected an earlier level parameter' <<'CPP'
law bad(@Type A, @Type<A> T, T x) proves(x==x);
CPP
refuse 'universe level overflow' <<'CPP'
law overflow(@Type<255+1> T) proves(true);
CPP
refuse 'static parameter used as a term' <<'CPP'
law escape(@Level u) proves (u == u);
CPP
refuse 'incompatible parametric Law application' <<'CPP'
law lifted(@Level u, @Type<u+1> T, T x) proves (x==x);
law wrong(@Level v, @Level w, @Type<v+1> T, T x) proves (x==x) { exact lifted(w,x); }
CPP
refuse 'incompatible parametric Law application' <<'CPP'
law ground(@Type U) proves (true);
law bad(@Prop P) proves (P ==> P) { exact ground(@Type); }
CPP
refuse 'universe successor overflow' <<'CPP'
law ground(@Type U) proves (true);
law bad(@Level i) proves (true) { exact ground(@Type<255>); }
CPP

# SCHEMA-004, SCHEMA-022, SCHEMA-067
cat > closures.cpp <<'CPP'
law prior(@Type T,@Fn<T,T> f,T x,T y) expects(x==y) proves(f(x)==f(y));
law composed(@Type T,@Fn<T,T> f,@Fn<T,T> g,T x,T y)
    expects(x==y) proves(g(f(x))==g(f(y))) { exact prior(lambda(T z){g(f(z))},x,y); }
law under(@Type T,@Fn<T,T> f) proves(forall (T k) { f(k)==f(k) });
law capture(@Type T,@Fn<T,T,T> g,T x) proves(forall (T k) { g(x,k)==g(x,k) })
    { exact under(lambda(T k){g(x,k)}); }
law higher(@Type T,@Fn<@Fn<T,T>,T> g,T x) proves(g(lambda(T y){x}) == g(lambda(T z){x}));
law take(@Type T,@Fn<T,@Prop> p,T x) expects(p(x)) proves(p(x));
law closed(@Type T,@Fn<T,@Prop> p,T x) expects(p(x)) proves(p(x))
    { exact take(lambda(T y){p(y)},x); }
law identity(@Prop P) proves(P ==> P);
law composite(@Prop P,@Prop Q) proves((P && Q) ==> (P && Q)) { exact identity(P && Q); }
law curry(@Type T,@Fn<T,@Fn<T,T>> f,@Fn<@Fn<T,T>,T> h,T x) proves(h(f(x)) == h(f(x)));
CPP
"$cppl" -std=c++20 -fsyntax-only closures.cpp --cppl-emit-evidence=closures.ev
"$recheck" closures.ev > closures.log
grep -Fq '10 proven assumption-free' closures.log
test "$(grep -c '(forall_elim ' closures.ev)" = 4
test "$(grep -c '(lambda ' closures.ev)" = 4
refuse 'instantiated result' <<'CPP'
law under(@Type T,@Fn<T,T> f) proves(forall (T k) { f(k)==f(k) });
law capture(@Type T,@Fn<T,T,T> g,T x) proves(forall (T k) { g(k,k)==g(k,k) })
    { exact under(lambda(T k){g(x,k)}); }
CPP
refuse 'incompatible parametric Law application' <<'CPP'
law prior(@Type T,@Fn<T,T> f,T x) proves(f(x)==f(x));
law wrong(@Type T,T x) proves(x==x) { exact prior(lambda(T a,T b){a},x); }
CPP
refuse 'incompatible parametric Law application' <<'CPP'
law prior(@Type T,@Fn<T,T> f,T x) proves(f(x)==f(x));
law wrong(@Type A,@Type B,A x,B y) proves(y==y) { exact prior(lambda(A a){y},x); }
CPP
refuse 'function or proposition comparison' <<'CPP'
law eta(@Type T,@Fn<T,T> f) proves(f == lambda(T x){f(x)});
CPP
refuse 'typed Law is not proven' <<'CPP'
law prior(@Prop P) expects(P) proves(P);
law missing(@Prop P, @Prop Q) expects(P) proves(P && Q) { exact prior(P && Q); }
CPP

# SCHEMA-023, SCHEMA-024. Neither the carrier nor a field signature
# identifies a particular dictionary or operation.
cat > structures.cpp <<'CPP'
@structure Ops(@Type T) { T zero; @Fn<T,T,T> plus; @Fn<T,T,T> times; }
law base(@Type T,@Instance<Ops<T>> d,T x,T y) expects(x==y) proves(d.plus(x,d.zero)==d.plus(y,d.zero));
law forward(@Type A,@Instance<Ops<A>> m,A y,A x) expects(x==y) proves(m.plus(x,m.zero)==m.plus(y,m.zero))
    { exact base(m,x,y); }
law supplied(@Type T,@Fn<T,T,T> f,@Fn<T,T,T> g,T e,T x,T y)
    expects(x==y) proves(f(e,x)==f(e,y)) { exact base(Ops(e,lambda(T a,T b){f(b,a)},g),x,y); }
law pointwise(@Type T,@Fn<T,T,T> f,T x,T y,T z) expects(x==y) proves(f(x,z)==f(y,z));
law projected(@Type T,@Instance<Ops<T>> m,T x,T y) expects(x==y) proves(m.times(x,m.zero)==m.times(y,m.zero))
    { exact pointwise(m.times,x,y,m.zero); }
CPP
"$cppl" -std=c++20 -fsyntax-only structures.cpp --cppl-emit-evidence=fields.ev
"$recheck" fields.ev > fields.log
grep -Fq '5 proven assumption-free' fields.log
test "$(grep -c '(forall_elim ' fields.ev)" = 3
grep -Fq '(record 0 (name_Ops 0)' fields.ev
grep -Fq '(invoke 1 (field_at 2)' fields.ev
refuse 'typed Law is not proven' <<'CPP'
@structure Ops(@Type T) { @Fn<T,T> next; @Fn<T,T> prev; }
law different(@Type T,@Instance<Ops<T>> m,T x) proves(m.next(x)==m.prev(x));
CPP
refuse 'typed Law is not proven' <<'CPP'
@structure Ops(@Type T) { @Fn<T,T> next; }
law different(@Type T,@Instance<Ops<T>> m,@Instance<Ops<T>> n,T x) proves(m.next(x)==n.next(x));
CPP
refuse 'instantiated result' <<'CPP'
@structure Ops(@Type T) { @Fn<T,T> next; }
law base(@Type T,@Instance<Ops<T>> m,T x) proves(m.next(x)==m.next(x));
law wrong(@Type T,@Instance<Ops<T>> m,@Instance<Ops<T>> n,T x)
    proves(m.next(x)==m.next(x)) { exact base(n,x); }
CPP
refuse 'different structure declaration' <<'CPP'
@structure Ops(@Type T) { @Fn<T,T> next; }
@structure Other(@Type T) { @Fn<T,T> next; }
law base(@Type T,@Instance<Ops<T>> m,T x) proves(m.next(x)==m.next(x));
law wrong(@Type T,@Instance<Other<T>> n,T x) proves(n.next(x)==n.next(x)) { exact base(n,x); }
CPP
refuse 'incompatible dictionary argument' <<'CPP'
@structure Ops(@Type T) { T zero; T one; }
law base(@Type T,@Instance<Ops<T>> m) proves(m.zero==m.zero);
law wrong(@Type T,T x) proves(x==x) { exact base(Ops(x)); }
CPP
refuse 'incompatible parametric Law application' <<'CPP'
@structure Ops(@Type T) { T zero; T one; }
law base(@Type T,@Instance<Ops<T>> m) proves(m.zero==m.zero);
law wrong(@Type T,@Type S,T x,S y) proves(x==x) { exact base(Ops(x,y)); }
CPP
refuse 'expected a level-zero structure carrier' <<'CPP'
@structure Ops(@Type T) { T zero; }
law wrong(@Type<1> T,@Instance<Ops<T>> m) proves(m.zero==m.zero);
CPP

# SCHEMA-005, SCHEMA-009, SCHEMA-010, SCHEMA-011, SCHEMA-025, SCHEMA-030
cat > domains.cpp <<'CPP'
law bounded(@N n,@Fin<n> i) proves(value(i)<n);
law reordered(@N k,@N n,@Fin<n> i) proves(value(i)<n) { exact bounded(n,i); }
law empty(@Fin<@N(0)> i) proves(false);
law below(@N n,@Subtype(@N k){k<n} x) proves(value(x)<n);
law projected(@Sigma(@N n){@Sized<@Z,n>} p) proves(size(snd(p))==fst(p));
law lengthOf(@N n,@Sized<@Z,n> s) proves(size(s)==n);
law fromPair(@Sigma(@N k){@Sized<@Z,k>} p) proves(size(snd(p))==fst(p))
    { exact lengthOf(fst(p),snd(p)); }
law castLength(@N n,@N m,@Sized<@Z,n> s) expects(h : n == m)
    proves(size(down(up(transport(s,m,h),0,1),0,1)) == m);
law castUse(@N m,@N n,@Sized<@Z,n> s) expects(eq : n == m)
    proves(size(transport(s,m,eq)) == m) { exact lengthOf(m,transport(s,m,eq)); }
law lookup(@N i,@Seq<@Z> s,@Z x) expects(h : i<size(s),at(s,i,h)==x) proves(x==at(s,i,h));
law lookupUse(@Seq<@Z> s,@Z x,@N i) expects(true,k : i<size(s),at(s,i,k)==x)
    proves(x==at(s,i,k)) { exact lookup(i,s,x); }
law key(@Map<@N,@Z> m,@N i,@Z v) expects(h : contains(m,i),at(m,i,h)==v) proves(v==at(m,i,h));
law sizedQuant(@N n,@Sized<@N,n> x) proves(forall (@Sized<@N,n> s) { size(s)==n });
law equivalent(@Prop P,@Prop Q) proves((P && Q) <==> (Q && P));
CPP
"$cppl" -std=c++20 -fsyntax-only domains.cpp --cppl-emit-evidence=domains.ev
"$recheck" domains.ev > domains.log
grep -Fq '14 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 14 obligations' domains.log
test "$(grep -c '(forall_elim ' domains.ev)" = 4
grep -Fq '(witness 1)' domains.ev
grep -Fq '(sized 0 (integer 0) (local 0))' domains.ev
refuse 'dependent argument index or domain mismatch' <<'CPP'
law ok(@N n,@Sized<@N,n> s) proves(true);
law wrong(@N n,@N m,@Sized<@N,n> s) expects(n==m) proves(true) { exact ok(m,s); }
CPP
refuse 'dependent argument index or domain mismatch' <<'CPP'
law ok(@N n,@Fin<n> i) proves(true);
law wrong(@N n,@N m,@Fin<n> i) proves(true) { exact ok(m,i); }
CPP
refuse 'typed Law is not proven' <<'CPP'
law nonempty(@N n,@Fin<n> i) proves(false);
CPP
refuse 'compare projected values only' <<'CPP'
law direct(@N n,@Fin<n> i) proves(i==i);
CPP
refuse 'mismatched transport proof' <<'CPP'
law bad(@N n,@N m,@Sized<@N,n> s) expects(h:m==n) proves(size(transport(s,m,h))==m);
CPP
refuse 'mismatched lift' <<'CPP'
law bad(@Type A,A x) proves(down(up(x,0,1),0,2)==x);
CPP
refuse 'mismatched index proof' <<'CPP'
law bad(@Seq<@Z> s,@Seq<@Z> t,@N i) expects(h:i<size(s)) proves(at(t,i,h)==at(t,i,h));
CPP
refuse 'mismatched membership proof' <<'CPP'
law bad(@Map<@N,@Z> m,@N i,@N j) expects(h:contains(m,i)) proves(at(m,j,h)==at(m,j,h));
CPP
refuse 'missing lexical witness' <<'CPP'
law bad(@Seq<@Z> s,@N i) expects(at(s,i,h)==at(s,i,h),h:i<size(s)) proves(true);
CPP
refuse 'typed Law is not proven' <<'CPP'
law bad(@N n,@Sized<@Z,n> s,@Sized<@Z,n> t) proves(heq(s,t));
CPP
refuse 'different types' <<'CPP'
law bad(@N n,@N m,@Sized<@N,n> s,@Sized<@N,m> t) expects(n==m) proves(heq(s,t));
CPP
refuse 'typed Law is not proven' <<'CPP'
law bad(@Prop P,@Prop Q) expects(P ==> Q) proves(P <==> Q);
CPP

# SCHEMA-002, SCHEMA-009, SCHEMA-067. An implicit sort can occur
# exclusively in the type of a pair, Pi binder or lambda result.
cat > inferred.cpp <<'CPP'
law pair(@Type A,@Sigma(A x){A} p) proves(fst(p)==fst(p));
law renamedPair(@Type B,@Sigma(B y){B} q) proves(fst(q)==fst(q)) { exact pair; }
law apply(@Type A,@Pi(A x){A} f) proves(forall(A x){f(x)==f(x)});
law named(@Type B,@Pi(B y){B} g) proves(forall(B y){g(y)==g(y)}) { exact apply(g); }
law anonymous(@Type B) proves(forall(B y){y==y}) { exact apply(lambda(B z){z}); }
law result(@Type A,@Pi(@N k){A} f) proves(forall(@N k){f(k)==f(k)});
law captured(@N n,@Sized<@Z,n> s) proves(forall(@N k){s==s}) { exact result(lambda(@N j){s}); }
law second(@Type A,@Sigma(@N i){A} p) proves(snd(p)==snd(p));
law outer(@N n,@Sigma(@N i){@Sized<@N,n>} p) proves(snd(p)==snd(p)) { exact second(p); }
law familyPi(@Type A,@Family<@Type> F,@Pi(@N k){F(A)} f) proves(forall(@N k){f(k)==f(k)});
law forwarded(@Type B,@Family<@Type> G,@Pi(@N i){G(B)} g)
    proves(forall(@N j){g(j)==g(j)}) { exact familyPi(G,g); }
law identity(@Prop P) proves(P ==> P);
law compound(@Prop P,@Prop Q) proves((P && Q) ==> (P && Q)) { exact identity(P && Q); }
CPP
"$cppl" -std=c++20 -fsyntax-only inferred.cpp --cppl-emit-evidence=inferred.ev
"$recheck" inferred.ev > inferred.log
grep -Fq '13 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 13 obligations' inferred.log
test "$(grep -c '(forall_elim ' inferred.ev)" = 7
test "$(grep -c '(forall_elim 2 (d' inferred.ev)" = 2
# Keep the byte count valid so the refusal reaches signature checking.
awk '/\(forall_elim 7 / {
    if (!sub(/\(sized 0 \(natural 0\) \(ref 0\)\)/, "(sized 0 (natural 0) (local 0))")) exit 1
    if (!match($0, /[0-9]+:schema1/)) exit 1
    $0 = substr($0, 1, RSTART-1) (substr($0, RSTART)+2) substr($0, RSTART+RLENGTH-8)
} { print }' inferred.ev > escaped.ev
reject_artifact inferred.ev escaped.ev escaped.log
grep -Fq 'unbound domain parameter' escaped.log
refuse 'unbound domain parameter' <<'CPP'
law base(@Type A,@Pi(@N n){A} f) proves(true);
law wrong(@Pi(@N n){@Sized<@Z,n>} f) proves(true) { exact base(f); }
CPP
refuse 'escaped domain parameter' <<'CPP'
law base(@Type A,@Pi(@N n,@Sized<@Z,n> s){A} f) proves(true);
law wrong(@Type T) proves(true) { exact base(lambda(@N k,@Sized<@Z,k> s){s}); }
CPP
refuse 'incompatible parametric Law application' <<'CPP'
law base(@Type A,@Sigma(A x){A} p) proves(true);
law wrong(@Type B,@Type C,@Sigma(B y){C} q) proves(true) { exact base(q); }
CPP
refuse 'incompatible parametric Law application' <<'CPP'
law base(@Type A,@Pi(@N k){A} f) proves(true);
law wrong(@Type<1> B,@Pi(@N k){B} g) proves(true) { exact base(g); }
CPP
refuse 'dependent signature arity mismatch' <<'CPP'
law base(@Type A,@Pi(A x){A} f) proves(true);
law wrong(@Type T) proves(true) { exact base(lambda(T x,T y){x}); }
CPP

# SCHEMA-009, SCHEMA-022, SCHEMA-067. Only the element or key determines A.
cat > inferred-collections.cpp <<'CPP'
law matrix(@Type A,@Pi(@N k,@Seq<@Seq<A>> a){@N} f) proves(true);
law vector(@Type A,@Pi(@N k,@Sized<A,k> a){@N} f) proves(true);
law length(@Type A,@Sigma(@N k){@Sized<A,k>} p) proves(size(snd(p))==fst(p));
law keyed(@Type A,@Pi(@N k){@Map<A,@N>} f) proves(true);
law higher(@Type A,@Pi(@N k,@Fn<@Sized<A,k>,@N> h){@N} f) proves(true);
CPP
"$cppl" -std=c++20 -c inferred-collections.cpp -o elements.o --cppl-emit-interface=elements.cppli
cp inferred-collections.cpp elements-use.cpp
cat >> elements-use.cpp <<'CPP'
law nested(@Type B,@Pi(@N i,@Seq<@Seq<B>> b){@N} g) proves(true) { exact matrix(g); }
law sized(@Type B,@Pi(@N i,@Sized<B,i> b){@N} g) proves(true) { exact vector(g); }
law visible(@Type B,@Sigma(@N i){@Sized<B,i>} q) proves(size(snd(q))==fst(q)) { exact length(q); }
law table(@Type B,@Pi(@N i){@Map<B,@N>} g) proves(true) { exact keyed(g); }
law operation(@Type B,@Pi(@N i,@Fn<@Sized<B,i>,@N> op){@N} g) proves(true) { exact higher(g); }
CPP
"$cppl" -std=c++20 -fsyntax-only elements-use.cpp --cppl-import-interface=elements.cppli --cppl-emit-evidence=elements.ev
"$recheck" elements.ev > elements.log
grep -Fq '10 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 10 obligations' elements.log
test "$(grep -c 'typed Law imported from .*elements.cppli' elements.ev)" = 5
for slot in 0 1 2 3 4; do
    test "$(grep -c "(forall_elim $slot (d" elements.ev)" = 1
done
refuse 'dependent function signature mismatch' <<'CPP'
law vector(@Type A,@Pi(@N i,@N j,@Sized<A,i> a){@N} f) proves(true);
law wrong(@Type B,@Pi(@N i,@N j,@Sized<B,j> b){@N} g) proves(true) { exact vector(g); }
CPP
refuse 'incompatible parametric Law application' <<'CPP'
law same(@Type A,@Pi(@N k,@Sized<A,k> a){@Seq<A>} f) proves(true);
law wrong(@Type B,@Type C,@Pi(@N i,@Sized<B,i> b){@Seq<C>} g) proves(true) { exact same(g); }
CPP

# SCHEMA-009, SCHEMA-021, SCHEMA-067. Reuse an earlier declaration
# through a nested family at its original index and instance.
cat > family-types.cpp <<'CPP'
law take(@Type A,@Family<@Type> F,F(@Seq<A>) x) proves(x==x);
law indexed(@Type A,@Family<@Type> F,@Pi(@N k){F(@Sized<A,k>)} f) proves(true);
law composed(@Type A,@Family<@Type> F,@Family<@Type> G,G(F(A)) x) proves(x==x);
law ordered(@Type A,@Family(@Type T,@N i){@Type} F,@N n,F(@Map<A,@N>,n) x,F(@Map<A,@N>,n) y)
    expects(x==y) proves(y==x);
CPP
"$cppl" -std=c++20 -c family-types.cpp -o family-types.o --cppl-emit-interface=family-types.cppli
cp family-types.cpp family-uses.cpp
cat >> family-uses.cpp <<'CPP'
law use(@Type B,@Family<@Type> G,G(@Seq<B>) y) proves(y==y) { exact take(G,y); }
law useIndex(@Type B,@Family<@Type> G,@Pi(@N i){G(@Sized<B,i>)} g) proves(true) { exact indexed(G,g); }
law useBoth(@Type B,@Family<@Type> H,@Family<@Type> J,J(H(B)) y) proves(y==y) { exact composed(H,J,y); }
law useMap(@Type B,@Family(@Type U,@N j){@Type} H,@N k,H(@Map<B,@N>,k) y,H(@Map<B,@N>,k) x)
    expects(x==y) proves(y==x) { exact ordered(H,k,x,y); }
CPP
"$cppl" -std=c++20 -fsyntax-only family-uses.cpp --cppl-import-interface=family-types.cppli --cppl-emit-evidence=family-types.ev
"$recheck" family-types.ev > family-types.log
grep -Fq '8 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 8 obligations' family-types.log
test "$(grep -c 'typed Law imported from .*family-types.cppli' family-types.ev)" = 4
for slot in 0 1 2 3; do
    test "$(grep -c "(forall_elim $slot (d" family-types.ev)" = 1
done
sed '/(forall_elim 2 /s/(fiber 2 (fiber 1 /(fiber 1 (fiber 2 /' family-types.ev > swapped-family.ev
reject_artifact family-types.ev swapped-family.ev swapped-family.log
grep -Fq 'unresolved type parameter' swapped-family.log
refuse 'unbound domain parameter' <<'CPP'
law base(@Type A,@Family<@Type> F,@Pi(@N k){F(A)} f) proves(true);
law wrong(@Family<@Type> G,@Pi(@N i){G(@Sized<@N,i>)} g) proves(true) { exact base(G,g); }
CPP
refuse 'dependent argument index or domain mismatch' <<'CPP'
law base(@Type A,@Family(@Type T,@N i){@Type} F,@N n,F(@Seq<A>,n) x) proves(true);
law wrong(@Type B,@Family(@Type U,@N j){@Type} G,@N n,@N m,G(@Seq<B>,m) y) proves(true) { exact base(G,n,y); }
CPP

# SCHEMA-003, SCHEMA-009, SCHEMA-021, SCHEMA-031
cat > dependent.cpp <<'CPP'
law familyReflexive(@Family<@N> F,@N n,F(n) x) proves(x==x);
law familyForward(@Family<@N> G,@N k,@N n,G(n) x) proves(x==x) { exact familyReflexive(G,n,x); }
law familySized(@N n,@Sized<@Z,n> x) proves(x==x)
    { exact familyReflexive(family(@N k){@Sized<@Z,k>},n,x); }
law familyType(@Type A,@Family<@Type> F,F(A) x) proves(x==x);
law inferType(@Type B,@Family<@Type> G,G(B) y) proves(y==y) { exact familyType; }
law familyIdentity(@Type T,T x) proves(x==x) { exact familyType(T,family(@Type U){U},x); }
law familyConcrete(@Z x) proves(x==x) { exact familyType(@Z,family(@Type U){U},x); }
law applyPi(@Pi(@N k,@Sized<@Z,k> xs){@N} f,@N n,@Sized<@Z,n> s) proves(f(n,s)==f(n,s));
law namedPi(@Pi(@N a,@Sized<@Z,a> z){@N} g,@N m,@Sized<@Z,m> t)
    proves(g(m,t)==g(m,t)) { exact applyPi(g,m,t); }
law betaPi(@N m,@Sized<@Z,m> t) proves(size(t)==size(t))
    { exact applyPi(lambda(@N a,@Sized<@Z,a> z){size(z)},m,t); }
law resultPi(@Pi(@N n){@Sized<@N,n>} f,@N i) proves(size(f(i))==i);
law piPredicate(@Family<@N> F,@Pi(@N k,F(k) a){@Prop} p,@N n,F(n) x) expects(p(n,x)) proves(p(n,x));
law piSpecialized(@N i,@Sized<@Z,i> t) expects(size(t)==i) proves(size(t)==i)
    { exact piPredicate(family(@N j){@Sized<@Z,j>},lambda(@N k,@Sized<@Z,k> a){size(a)==k},i,t); }
CPP
"$cppl" -std=c++20 -fsyntax-only dependent.cpp --cppl-emit-evidence=dependent.ev
"$recheck" dependent.ev > dependent.log
grep -Fq '13 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 13 obligations' dependent.log
test "$(grep -c '(forall_elim ' dependent.ev)" = 8
grep -Fq '(family_body 0 (natural 0) (sized 0 (integer 0) (local 0)))' dependent.ev
grep -Fq '(pi 0 (natural 0) (fiber 0 (local 0)) (prop 0))' dependent.ev
refuse 'dependent call domain mismatch' <<'CPP'
law bad(@Pi(@N a,@Sized<@Z,a> z){@N} f,@N i,@N j,@Sized<@Z,j> x) proves(f(i,x)==f(i,x));
CPP
refuse 'dependent lambda type mismatch' <<'CPP'
law base(@Pi(@N a,@Sized<@Z,a> z){@N} f) proves(true);
law wrong(@N i) proves(true) { exact base(lambda(@N k,@Sized<@Z,i> s){size(s)}); }
CPP
refuse 'dependent function signature mismatch' <<'CPP'
law base(@Pi(@N a){@Sized<@Z,a>} f) proves(true);
law wrong(@N i,@Pi(@N a){@Sized<@Z,i>} g) proves(true) { exact base(g); }
CPP
refuse 'dependent argument index or domain mismatch' <<'CPP'
law base(@Family<@N> F,@N n,F(n) x) proves(true);
law wrong(@Family<@N> G,@N i,@N j,G(i) x) proves(true) { exact base(G,j,x); }
CPP
refuse 'different family universe' <<'CPP'
law wrong(@Type<1> T,@Family<@Type> F,F(T) x) proves(true);
CPP
refuse 'different family index type' <<'CPP'
law wrong(@Family<@N> F,@Z n,F(n) x) proves(true);
CPP
refuse 'different types' <<'CPP'
law wrong(@Family<@N> F,@Family<@N> G,@N n,F(n) x,G(n) y) proves(x==y);
CPP
refuse 'family argument domain mismatch' <<'CPP'
law base(@Family<@N> F) proves(true);
law wrong(@N i) proves(true) { exact base(family(@Type U){@Z}); }
CPP
refuse 'expected a family of value types' <<'CPP'
law base(@Family<@N> F) proves(true);
law wrong(@N i) proves(true) { exact base(family(@N k){@Prop}); }
CPP
refuse 'escaped domain parameter' <<'CPP'
law base(@Family<@N> F) proves(true);
law wrong(@N i) proves(true) { exact base(family(@N k){@Sized<@N,i>}); }
CPP

# FORALL-001, EXISTS-001, EXISTS-004, EXISTS-005, SCHEMA-026
cat > quantified.cpp <<'CPP'
law witness(@Type T,@Fn<T,@Prop> p,T x) expects(p(x)) proves(exists (T y){p(y)});
law reuseWitness(@Type U,@Fn<U,@Prop> q,U x) expects(q(x)) proves(exists (U y){q(y)})
    { exact witness(q,x); }
law every(@Type T,@Fn<T,@Prop> p,T x) expects(forall (T y){p(y)}) proves(p(x));
law allToAll(@Type T,@Fn<T,@Prop> p) expects(forall (T y){p(y)}) proves(forall (T z){p(z)});
law unpack(@Type T,@Prop P,@Fn<T,@Prop> p)
    expects(exists (T x){p(x)},forall (T x){p(x) ==> P}) proves(P);
law local(@Type T,@Fn<T,@Prop> p)
    proves((exists (T x){p(x)}) ==> (exists (T y){p(y)}));
law repeat(@Type T,@Fn<T,T,@Prop> p,T a,T b)
    expects(p(b,a)) proves(exists(T x,T y){p(x,y)});
law underArrow(@Type A,@Fn<A,@Prop> q)
    proves((forall (A y){q(y)}) ==> (forall (A z){q(z)}));
law indexedWitness(@N n,@Sized<@N,n> xs) proves(exists (@Sized<@N,n> t){size(t)==n});
law scalarWitness(@Prop P) proves(exists (@N n){n==@N(0)});
CPP
"$cppl" -std=c++20 -fsyntax-only quantified.cpp --cppl-emit-evidence=quantified.ev
"$recheck" quantified.ev > quantified.log
grep -Fq '10 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 10 obligations' quantified.log
test "$(grep -c '(forall_elim ' quantified.ev)" = 1
grep -Fq '(some 0 (rigid 0)' quantified.ev
grep -Fq '(all 0 (rigid 0)' quantified.ev
refuse 'typed Law is not proven' <<'CPP'
law emptyType(@Type A) proves(exists (A x){x==x});
CPP
refuse 'typed Law is not proven' <<'CPP'
law escape(@Type A,@Fn<A,@Prop> p,A x) expects(exists(A y){p(y)}) proves(p(x));
CPP
refuse 'typed Law is not proven' <<'CPP'
law independent(@Type A,@Fn<A,@Prop> p,@Fn<A,@Prop> q)
    expects(exists(A x){p(x)},exists(A y){q(y)}) proves(exists(A z){p(z)&&q(z)});
CPP
refuse 'typed Law is not proven' <<'CPP'
law stale(@N n,@N m,@Sized<@Z,n> x) proves(exists(@Sized<@Z,m> y){size(y)==m});
CPP
refuse 'typed Law is not proven' <<'CPP'
law fake(@Type A,@Type B,B x) proves(exists(A y){y==y});
CPP
refuse 'typed Law is not proven' <<'CPP'
law wrong(@Type A,@Fn<A,@Prop> p) expects(exists(A x){p(x)}) proves(forall(A x){p(x)});
CPP

# FORALL-001, SCHEMA-009. One instance specializes a whole premise: a binder
# that the conjunct proven does not read takes a parameter of its type.
cat > unread.cpp <<'CPP'
law unread(@Type T,@Fn<T,T,@Prop> r,@Fn<T,T,T> j,T a,T b,T c)
    expects(h : forall(T x,T y,T z){r(x,y) && (r(x,z) ==> r(j(x,y),z))})
    proves(r(a,b) && (r(a,c) ==> r(j(a,b),c)));
law inhabited(@Type T,@Type U,@Fn<T,T,@Prop> r,@Fn<U,@Prop> q,T a,T b,U u)
    expects(h : forall(T x,T y,U z){r(x,y) && q(z)}) proves(r(a,b) && r(b,a));
CPP
"$cppl" -std=c++20 -fsyntax-only unread.cpp --cppl-emit-evidence=unread.ev
"$recheck" unread.ev > unread.log
grep -Fq '2 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 2 obligations' unread.log
# No parameter has the type of the unread binder, which may be empty.
refuse 'typed Law is not proven' <<'CPP'
law vacuous(@Type T,@Type U,@Fn<T,T,@Prop> r,@Fn<U,@Prop> q,T a,T b)
    expects(h : forall(T x,T y,U z){r(x,y) && q(z)}) proves(r(a,b) && r(b,a));
CPP

# SCHEMA-009, SCHEMA-010, SCHEMA-026, FORALL-001, EXISTS-001.
cat > finite.cpp <<'CPP'
law vacant(@Fn<@Fin<@N(0)>,@Prop> p) proves((forall(@Fin<@N(0)> i){p(i)}) <==> true);
law noWitness(@Fn<@Fin<@N(0)>,@Prop> p) proves((exists(@Fin<@N(0)> i){p(i)}) <==> false);
law impossibleFinite(@Prop P) expects(exists(@Fin<@N(0)> i){true}) proves(P);
law specializeIndex(@N n,@Fn<@Fin<n>,@Prop> p,@Fin<n> i) expects(forall(@Fin<n> j){p(j)}) proves(p(i));
law supplyIndex(@N n,@Fn<@Fin<n>,@Prop> p,@Fin<n> i) expects(p(i)) proves(exists(@Fin<n> j){p(j)});
law inBounds(@N n,@Fin<n> sample) proves(forall(@Fin<n> j){value(j)<n});
law pairIndex(@Sigma(@N n){@Fin<n>} pair) proves(value(snd(pair)) < fst(pair));
law applyIndex(@Pi(@N n,@Fin<n> i){@Prop} p,@N n,@Fin<n> i) expects(p(n,i)) proves(p(n,i));
law nestedEmpty(@Prop P) proves(P <==> (P && (forall(@Fin<@N(0)> j){false})));
CPP
"$cppl" -std=c++20 -c finite.cpp -o finite.o --cppl-emit-interface=finite.cppli
cp finite.cpp finite-use.cpp
cat >> finite-use.cpp <<'CPP'
law again(@Fn<@Fin<@N(0)>,@Prop> q) proves((forall(@Fin<@N(0)> k){q(k)}) <==> true) { exact vacant(q); }
law caller(@N m,@Fn<@Fin<m>,@Prop> q,@Fin<m> j) expects(q(j)) proves(exists(@Fin<m> k){q(k)}) { exact supplyIndex(m,q,j); }
CPP
"$cppl" -std=c++20 -fsyntax-only finite-use.cpp --cppl-import-interface=finite.cppli \
    --cppl-emit-evidence=finite.ev
"$recheck" finite.ev > finite.log
grep -Fq '11 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 11 obligations' finite.log
test "$(grep -c 'typed Law imported from .*finite.cppli' finite.ev)" = 9
grep -Fq '(forall_elim 0 (d' finite.ev
grep -Fq '(forall_elim 4 (d' finite.ev
for edit in '6s/(nat_lit 0)/(nat_lit 1)/g' '6s/(ref 1)/(ref 2)/' '6s/(all 0/(all 1/'; do
    sed "$edit" finite.ev > bad-bound.ev
    reject_artifact finite.ev bad-bound.ev reject.log
done
refuse 'typed Law is not proven' <<'CPP'
law nonempty(@Prop P) proves(exists(@Fin<@N(0)> i){true});
CPP
refuse 'typed Law is not proven' <<'CPP'
law wrong(@Fn<@Fin<@N(1)>,@Prop> p) proves((forall(@Fin<@N(1)> i){p(i)}) <==> true);
CPP
refuse 'typed Law is not proven' <<'CPP'
law wrong(@N n,@Fn<@Fin<n>,@Prop> p) proves(!(exists(@Fin<n> i){p(i)}));
CPP
refuse 'argument has a different type' <<'CPP'
law illTyped(@Fn<@Fin<@N(1)>,@Prop> p) proves(forall(@Fin<@N(0)> i){p(i)});
CPP
refuse 'expected natural finite bound' <<'CPP'
law bad(@Prop P) proves(forall(@Fin<@Z(0)> i){true});
CPP
refuse 'compare projected values only' <<'CPP'
law bad(@Prop P) proves(forall(@Fin<@N(0)> i){i==i});
CPP
refuse 'dependent call domain mismatch' <<'CPP'
law bad(@Pi(@N k,@Fin<k> i){@Prop} p,@N n,@N m,@Fin<m> i) proves(p(n,i));
CPP
refuse "[kernel-rejection]: law 'stale' is not proven" <<'CPP'
law stale(@N n,@N m,@Fin<n> i) proves(exists(@Fin<m> j){value(i)==value(j)});
CPP

# SCHEMA-009, SCHEMA-026, SCHEMA-067. Each leaf checks its own calls.
cat > combined.cpp <<'CPP'
law pairAndAll(@Type T,@Fn<T,@Prop> p,@Sigma(T x){T} s)
    expects(forall(T x){p(x)}) proves((exists(T y){p(y)}) && (forall(T y){p(y) && p(y)}));
law both(@Type A,@Type B,@Fn<A,@Prop> p,@Fn<B,@Prop> q,@Sigma(A x){A} s)
    expects(p(snd(s)),true && (exists(B y){q(y)})) proves(exists(A x,B y){p(x) && q(y)});
law openAll(@Type T,@Fn<T,@Prop> p,@Fn<T,@Prop> q)
    expects(true && (exists(T y){q(y)}),forall(T x){p(x)}) proves((exists(T y){q(y) && p(y)}) && (forall(T z){p(z) && p(z)}));
law finitePair(@Type T,@N n,@Sigma(T x){T} s)
    expects(n<@N(1)) proves((forall(@Fin<n> i){false}) && (exists(T x){true}));
law two(@Type A,@Type B,@Fn<A,B> f,@Fn<B,A> g)
    proves((forall(A x){exists(B y){true}}) && (forall(B y){exists(A x){true}}));
law nested(@Family<@N> F,@Pi(@N k){F(k)} f)
    proves((forall(@N i){exists(F(i) x){true}}) && (forall(@N j){exists(F(j) y){true}}));
law requirePair(@Type A,@Type B,@Fn<A,@Prop> p,@Fn<B,@Prop> q)
    expects(exists(A x,B y){p(x) && q(y)}) proves(true);
CPP
"$cppl" -std=c++20 -c combined.cpp -o combined.o --cppl-emit-interface=combined.cppli
cp combined.cpp combined-use.cpp
cat >> combined-use.cpp <<'CPP'
law useBoth(@Type A,@Type B,@Fn<A,@Prop> p,@Fn<B,@Prop> q,@Sigma(A x){A} s)
    expects(p(snd(s)),true && (exists(B y){q(y)})) proves(true) { exact requirePair(p,q); }
law useNested(@Family<@N> G,@Pi(@N k){G(k)} g)
    proves((forall(@N j){exists(G(j) y){true}}) && (forall(@N i){exists(G(i) x){true}}))
    { exact nested(G,g); }
CPP
"$cppl" -std=c++20 -fsyntax-only combined-use.cpp --cppl-import-interface=combined.cppli \
    --cppl-emit-evidence=combined.ev --cppl-emit-projection=combined.ii
"$recheck" combined.ev > combined.log
grep -Fq '9 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 9 obligations' combined.log
test "$(grep -c 'typed Law imported from .*combined.cppli' combined.ev)" = 7
test "$(grep -c '(combined 0 (direct 0)' combined.ev)" = 5
grep -Fq '(combined 1 (direct 0))' combined.ev
grep -Fq '(combined 0 (forall_elim 6 ' combined.ev
grep -Fq '(forall_elim 5 ' combined.ev
grep -Fq '(witness 0 (call 2 (ref 4))) (witness 1 (call 3 (ref 4)))' combined.ev
if grep -Eq 'useNested|pairAndAll|requirePair' combined.ii; then exit 1; fi
sed 's/(witness 1 /(witness 0 /' combined.ev > duplicate-leaf.ev
reject_artifact combined.ev duplicate-leaf.ev duplicate-leaf.log
sed 's/(witness 1 (call 3 /(witness 1 (call 2 /' combined.ev > wrong-leaf.ev
reject_artifact combined.ev wrong-leaf.ev wrong-leaf.log
sed 's/(combined 0 (forall_elim 6 /(combined 0 (forall_elim 5 /' combined.ev > wrong-combination.ev
reject_artifact combined.ev wrong-combination.ev wrong-combination.log
refuse kernel-rejection <<'CPP'
law unrelated(@Type A,@Type B,@Fn<A,B> f)
    proves((forall(A x){exists(B y){true}}) && (exists(B y){true}));
CPP
refuse kernel-rejection <<'CPP'
law wrong(@Type A,@Type B,@Fn<A,@Prop> p,@Fn<B,@Prop> q,@Sigma(A x){A} s)
    expects(p(snd(s)),true && (exists(B y){q(y)})) proves(exists(A x,B y){p(x) && !q(y)});
CPP
refuse kernel-rejection <<'CPP'
law oneEmpty(@Type T,@N n,@Sigma(T x){T} s)
    expects(n<@N(1)) proves((forall(@Fin<n> i){false}) && (exists(@Fin<n> i){true}));
CPP

# SCHEMA-026, FORALL-001, EXISTS-005. Open each side in its own telescope.
cat > separated.cpp <<'CPP'
law splitAll(@Type T,@Fn<T,@Prop> p,@Fn<T,@Prop> q) expects(forall(T x){p(x) && q(x)}) proves((forall(T y){p(y)}) && (forall(T z){q(z)}));
law splitSome(@Type T,@Fn<T,@Prop> p,@Fn<T,@Prop> q) proves((exists(T x){p(x) || q(x)}) <==> ((exists(T x){p(x)}) || (exists(T y){q(y)})));
law noSome(@Type T,@Fn<T,@Prop> p) proves((!(exists(T x){p(x)})) <==> (forall(T x){!p(x)}));
law commute(@Type A,@Type B,@Fn<A,B,@Prop> p) proves((forall(A a,B b){p(a,b)}) <==> (forall(B b,A a){p(a,b)}));
law dual(@Type T,@Fn<T,@Prop> p,@Prop R) proves(((exists(T x){p(x)}) ==> R) <==> (forall(T x){p(x) ==> R}));
law underBinder(@Family<@N> F,@Pi(@N k,F(k) a){@Prop} p)
    proves(forall(@N k){(!(exists(F(k) x){p(k,x)})) <==> (forall(F(k) x){!p(k,x)})});
law needsBoth(@Type T,@Fn<T,@Prop> p,@Fn<T,@Prop> q)
    expects(forall(T x){p(x)},forall(T y){q(y)}) proves(true);
CPP
"$cppl" -std=c++20 -c separated.cpp -o separated.o --cppl-emit-interface=separated.cppli
cp separated.cpp separated-use.cpp
cat >> separated-use.cpp <<'CPP'
law useBoth(@Type A,@Fn<A,@Prop> a,@Fn<A,@Prop> b)
    expects(forall(A x){b(x) && a(x)}) proves(true) { exact needsBoth(a,b); }
law reverse(@Type T,@Type U,@Fn<T,U,@Prop> r)
    proves((forall(T a,U b){r(a,b)}) <==> (forall(U b,T a){r(a,b)})) { exact commute(r); }
CPP
"$cppl" -std=c++20 -fsyntax-only separated-use.cpp --cppl-import-interface=separated.cppli \
    --cppl-emit-evidence=separated.ev --cppl-emit-projection=separated.ii
"$recheck" separated.ev > separated.log
grep -Fq '9 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 9 obligations' separated.log
test "$(grep -c 'typed Law imported from .*separated.cppli' separated.ev)" = 7
test "$(grep -c '(branches 0 (direct 0))' separated.ev)" = 6
grep -Fq '(branches 0 (forall_elim 6 ' separated.ev
grep -Fq '(forall_elim 3 ' separated.ev
if grep -Eq 'useBoth|underBinder|splitAll' separated.ii; then exit 1; fi
sed '6s/(branches 0 /(branches 1 /' separated.ev > wrong-branches.ev
reject_artifact separated.ev wrong-branches.ev wrong-branches.log
sed 's/(branches 0 (forall_elim 6 /(branches 0 (forall_elim 5 /' separated.ev > wrong-both.ev
reject_artifact separated.ev wrong-both.ev wrong-both.log
refuse 'kernel-rejection' <<'CPP'
law leak(@Type A) proves((forall(A x){true}) && (exists(A y){true}));
CPP
refuse 'kernel-rejection' <<'CPP'
law missing(@Type A,@Fn<A,@Prop> p,@Fn<A,@Prop> q) expects(forall(A x){p(x)})
    proves((forall(A x){p(x)}) && (forall(A y){q(y)}));
CPP
refuse 'kernel-rejection' <<'CPP'
law oneDirection(@Type A,@Fn<A,@Prop> p,@Fn<A,@Prop> q) expects(forall(A x){p(x) ==> q(x)})
    proves((forall(A x){p(x)}) <==> (forall(A y){q(y)}));
CPP
refuse 'kernel-rejection' <<'CPP'
law independent(@Type A,@Fn<A,@Prop> p,@Fn<A,@Prop> q)
    proves(((exists(A x){p(x)}) && (exists(A y){q(y)})) ==> (exists(A z){p(z) && q(z)}));
CPP
refuse 'kernel-rejection' <<'CPP'
law otherCase(@Type A,@Fn<A,@Prop> p,@Fn<A,@Prop> q)
    proves(((exists(A x){p(x)}) || (exists(A y){q(y)})) ==> (exists(A x){p(x)}));
CPP

# SCHEMA-009, SCHEMA-026. Select a later index only at the requested fiber.
cat > indexed-calls.cpp <<'CPP'
law target(@Family<@N> F,@Pi(@N k){F(k)} f,@N n,@N m) proves(exists(F(m) x){true});
law guided(@Family<@N> F,@Family<@N> G,@Pi(@N k,F(k) a){G(k)} f,@N n,@N m,F(m) x) proves(exists(G(m) y){true});
law inferred(@Type T,@Family<@N> F,@Pi(@N k,F(k) a){T} f,@N n,@N m,F(m) x) proves(exists(T y){true});
law zeroFiber(@Family<@N> F,@Pi(@N k){F(k)} f,@N n) proves(exists(F(@N(0)) x){true});
law diagonal(@Type T,@Family(@N a,@N b){@Type} F,@Pi(@N k,F(k,k) a){T} f,
    @N n,@N m,F(n,m) x,F(m,m) y) proves(exists(T z){true});
law reordered(@Family<@N> H,@Pi(@N k){H(k)} h,@N m,@N n)
    proves(exists(H(m) x){true}) { exact target(H,h,n,m); }
CPP
"$cppl" -std=c++20 -fsyntax-only indexed-calls.cpp --cppl-emit-evidence=indexed-calls.ev
"$recheck" indexed-calls.ev > indexed-calls.log
grep -Fq '6 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 6 obligations' indexed-calls.log
test "$(grep -c '(supply 0 (direct 0)' indexed-calls.ev)" = 5
grep -Fq '(call 2 (ref 4) (ref 6))' indexed-calls.ev
grep -Fq '(forall_elim 0 ' indexed-calls.ev
sed '6s/(call 1 (ref 3))/(call 1 (ref 2))/' indexed-calls.ev > other-fiber.ev
reject_artifact indexed-calls.ev other-fiber.ev other-fiber.log
refuse 'kernel-rejection' <<'CPP'
law offDiagonal(@Type T,@Family(@N a,@N b){@Type} F,@Pi(@N k,F(k,k) a){T} f,
    @N n,@N m,F(n,m) x) proves(exists(T z){true});
CPP

# SCHEMA-029,067. Verify the paths, repeated premises and whole proposition actuals.
cat > paths.cpp <<'CPP'
law multi(@Type A,@Type B,@Type C,@Fn<A,B,C> f,A x,A y,B u,B v)
    expects(x==y,u==v) proves(f(x,u)==f(y,v));
law transitive(@Type A,@Type B,@Fn<A,A,B> f,A x,A y,A z)
    expects(x==y,z==y) proves(f(x,z)==f(z,x));
law repeated(@Type A,@Fn<A,A> f,A x,A y) expects(x==x,x==y,y==x) proves(f(x)==f(y));
law reflexive(@Type T,@Fn<T,T> f,T x) proves(f(x)==f(x));
law identity(@Prop P) expects(P) proves(P);
CPP
"$cppl" -std=c++20 -c paths.cpp -o paths.o --cppl-emit-interface=paths.cppli
cp paths.cpp paths-use.cpp
cat >> paths-use.cpp <<'CPP'
law reorder(@Type A,@Type B,@Type C,@Fn<A,B,C> f,A y,A x,B v,B u)
    expects(v==u,y==x) proves(f(x,u)==f(y,v)) { exact multi(f,x,y,u,v); }
law collapse(@Type A,@Type B,@Type C,@Fn<A,B,C> f,A x,B u)
    proves(f(x,u)==f(x,u)) { exact multi(f,x,x,u,u); }
law one(@Type A,@Type B,@Type C,@Fn<A,B,C> f,A x,A y,B u)
    expects(x==y) proves(f(x,u)==f(y,u)) { exact multi(f,x,y,u,u); }
law compound(@Type T,@Fn<T,T> f,T x,T y)
    expects(x==y) proves(f(x)==f(y)) { exact identity(f(x)==f(y)); }
law closed(@Type T,@Fn<T,T> f,T x) proves(f(x)==f(x)) { exact identity(f(x)==f(x)); }
CPP
"$cppl" -std=c++20 -fsyntax-only paths-use.cpp --cppl-import-interface=paths.cppli --cppl-emit-evidence=paths.ev
"$recheck" paths.ev > paths.log
grep -Fq '10 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 10 obligations' paths.log
test "$(grep -c 'typed Law imported from .*paths.cppli' paths.ev)" = 5
test "$(grep -c '(forall_elim 0 ' paths.ev)" = 3
test "$(grep -c '(forall_elim 4 ' paths.ev)" = 2
refuse kernel-rejection <<'CPP'
law broken(@Type A,@Type B,@Fn<A,A,B> f,A x,A y,A z,A w)
    expects(x==y,z==w) proves(f(x,z)==f(z,x));
CPP
refuse 'instantiated result' <<'CPP'
law identity(@Prop P) expects(P) proves(P);
law mismatch(@Type T,@Fn<T,T> f,T x,T y) expects(x==y) proves(f(x)==f(y)) { exact identity(x==y); }
CPP

# SCHEMA-026,067. Equal domains do not make witness properties interchangeable.
cat > tuples.cpp <<'CPP'
law tag(@Type A,@Type B,@Fn<A,B> f,@Fn<A,@Prop> p,@Fn<B,@Prop> q,A x,A y)
    expects(p(y),forall(A z){p(z) ==> q(f(z))}) proves(exists(B u){q(u)});
law second(@Type A,@Type B,@Fn<A,A,B> f,@Fn<B,@Prop> q,A x,A y)
    expects(forall(A z){z==y ==> q(f(x,z))}) proves(exists(B u){q(u)});
law both(@Type A,@Type B,@Fn<A,A,B> f,@Fn<B,@Prop> q,A x,A y)
    expects(forall(A z){z==y ==> q(f(z,z))}) proves(exists(B u){q(u)});
law reversed(@Type A,@Type B,@Type C,@Fn<B,C> g,@Fn<A,B> f,@Fn<C,@Prop> p,A a,A b)
    expects(forall(A x){x==b ==> p(g(f(x)))}) proves(exists(C y){p(y)});
law dependent(@Type A,@Family(@N k){@Type} F,@Pi(@N k,F(k) a){A} f,@Fn<A,@Prop> p,@N n,F(n) x,F(n) y)
    expects(forall(F(n) z){z==y ==> p(f(n,z))}) proves(exists(A u){p(u)});
law eighth(@Type A,@Type B,@Fn<A,B> f,@Fn<B,@Prop> q,A a,A b,A c,A d,A e,A g,A h,A i)
    expects(forall(A z){z==i ==> q(f(z))}) proves(exists(B u){q(u)});
law need(@Type A,@Fn<A,@Prop> p) expects(exists(A a){p(a)}) proves(true);
CPP
"$cppl" -std=c++20 -c tuples.cpp -o tuples.o --cppl-emit-interface=tuples.cppli
cp tuples.cpp tuple-use.cpp
cat >> tuple-use.cpp <<'CPP'
law use(@Type A,@Type B,@Fn<A,B> f,@Fn<B,@Prop> q,A x,A y)
    expects(forall(A z){z==y ==> q(f(z))}) proves(true) { exact need(q); }
CPP
"$cppl" -std=c++20 -fsyntax-only tuple-use.cpp --cppl-import-interface=tuples.cppli --cppl-emit-evidence=tuples.ev
"$recheck" tuples.ev > tuples.log
grep -Fq '8 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 8 obligations' tuples.log
test "$(grep -c 'typed Law imported from .*tuples.cppli' tuples.ev)" = 7
test "$(grep -c '(supply 0 (direct 0)' tuples.ev)" = 6
grep -Fq '(supply 0 (direct 0) (call 2 (ref 6)))' tuples.ev
grep -Fq '(supply 0 (direct 0) (call 2 (ref 4) (ref 5)))' tuples.ev
grep -Fq '(supply 0 (direct 0) (call 2 (ref 5) (ref 5)))' tuples.ev
grep -Fq '(supply 0 (direct 0) (call 3 (call 4 (ref 7))))' tuples.ev
grep -Fq '(supply 0 (direct 0) (call 2 (ref 4) (ref 6)))' tuples.ev
grep -Fq '(supply 0 (direct 0) (call 2 (ref 11)))' tuples.ev
grep -Fq '(supply 0 (forall_elim 6 ' tuples.ev
sed 's/(supply 0 (direct 0) (call 2 (ref 6)))/(supply 0 (direct 0) (call 2 (ref 5)))/' tuples.ev > wrong-tuple.ev
reject_artifact tuples.ev wrong-tuple.ev wrong-tuple.log
refuse kernel-rejection <<'CPP'
law missing(@Type A,@Type B,@Fn<A,B> f,@Fn<A,@Prop> p,@Fn<B,@Prop> q,A x,A y)
    expects(forall(A z){p(z) ==> q(f(z))}) proves(exists(B u){q(u)});
CPP
refuse kernel-rejection <<'CPP'
law unrelated(@Type A,@Type B,@Fn<A,B> f,@Fn<A,@Prop> p,@Fn<B,@Prop> q,A x,A y)
    expects(p(x),forall(A z){p(z) && z==y ==> q(f(z))}) proves(exists(B u){q(u)});
CPP

# SCHEMA-009,022,026. Specialize both sides of an operation at the same index.
cat > indexed-op.cpp <<'CPP'
law base(@Type A,@Pi(@N k){@Fn<A,A>} f) proves(true);
law byGoal(@Family(@N k){@Type} F,@Pi(@N k){@Fn<@N,F(k)>} f,@N n,@N m)
    proves(exists(F(m) z){true});
law guided(@Family(@N i){@Type} F,@Family(@N i){@Type} G,@Pi(@N k){@Fn<F(k),G(k)>} f,
    @N n,@N m,F(m) a) proves(exists(G(m) y){true});
law byArgument(@Type A,@Family(@N i){@Type} F,@Pi(@N k){@Fn<F(k),A>} f,@N n,@N m,F(m) a)
    proves(exists(A y){true});
law sizedAt(@Type R,@Pi(@N k){@Fn<@Sized<@N,k>,R>} f,@N n,@N m,@Sized<@N,m> a)
    proves(exists(R z){true});
law compose(@Type A,@Type B,@Type C,@Pi(@Fn<A,B> g){@Fn<B,C>} f,@Fn<A,B> op,B b)
    proves(exists(C c){true});
law applyAt(@Family(@N i){@Type} F,@Family(@N i){@Type} G,@Family(@N i){@Type} H,
    @Pi(@N k,@Fn<F(k),G(k)> op,F(k) a){H(k)} f,@N n,@N m,@Fn<F(m),G(m)> g,F(m) x)
    proves(exists(H(m) y){true});
law under(@Type T,@Pi(@Fn<T,T> op){T} f) proves(f(lambda(T a){a})==f(lambda(T b){b}));
law apply(@Type A,@Type B,@Pi(@Fn<A,B> op,A a){B} f,@Fn<A,B> g,A x) proves(f(g,x)==f(g,x));
CPP
"$cppl" -std=c++20 -c indexed-op.cpp -o indexed-op.o --cppl-emit-interface=indexed-op.cppli
cp indexed-op.cpp indexed-op-use.cpp
cat >> indexed-op-use.cpp <<'CPP'
law byName(@Type T,@Pi(@N i){@Fn<T,T>} g) proves(true) { exact base(g); }
law byLambda(@Type T) proves(true) { exact base(lambda(@N k){lambda(T z){z}}); }
law applied(@Type A,@Type B,@Fn<A,B> g,A x) proves(g(x)==g(x))
    { exact apply(lambda(@Fn<A,B> h,A z){h(z)},g,x); }
law useGoal(@Family(@N i){@Type} G,@Pi(@N i){@Fn<@N,G(i)>} g,@N m,@N n)
    proves(exists(G(m) z){true}) { exact byGoal(G,g,n,m); }
CPP
"$cppl" -std=c++20 -fsyntax-only indexed-op-use.cpp --cppl-import-interface=indexed-op.cppli \
    --cppl-emit-evidence=indexed-op.ev
"$recheck" indexed-op.ev > indexed-op.log
grep -Fq '13 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 13 obligations' indexed-op.log
test "$(grep -c 'typed Law imported from .*indexed-op.cppli' indexed-op.ev)" = 9
test "$(grep -c '(forall_elim ' indexed-op.ev)" = 4
grep -Fq '(reapply 1 (call 1 (ref 3)) (ref 2))' indexed-op.ev
grep -Fq '(reapply 1 (call 2 (ref 4)) (ref 5))' indexed-op.ev
grep -Fq '(supply 0 (direct 0) (call 3 (ref 5) (ref 6) (ref 7)))' indexed-op.ev
sed 's/(call 3 (ref 5) (ref 6) (ref 7))/(call 3 (ref 4) (ref 6) (ref 7))/' indexed-op.ev > wrong-indexed-op.ev
reject_artifact indexed-op.ev wrong-indexed-op.ev wrong-indexed-op.log
sed 's/(reapply 1 (call 2 (ref 4))/(reapply 1 (call 2 (ref 3))/' indexed-op.ev > wrong-result-op.ev
reject_artifact indexed-op.ev wrong-result-op.ev wrong-result-op.log
refuse 'dependent call domain mismatch' <<'CPP'
law bad(@Family(@N i){@Type} F,@Family(@N i){@Type} G,
    @Pi(@N k,@Fn<F(k),G(k)> op,F(k) a){G(k)} f,@N n,@N m,@Fn<F(m),G(m)> g,F(n) x)
    proves(f(n,g,x)==f(n,g,x));
CPP
refuse 'unbound domain parameter' <<'CPP'
law seed(@Type A,@Pi(@N k){@Fn<A,A>} f) proves(true);
law escape(@Pi(@N k){@Fn<@Sized<@N,k>,@Sized<@N,k>>} g) proves(true) { exact seed(g); }
CPP
refuse 'incompatible parametric Law application' <<'CPP'
law seed(@Type A,@Pi(@N k){@Fn<A,A>} f) proves(true);
law conflict(@Type T,@Type U,@Pi(@N k){@Fn<T,U>} g) proves(true) { exact seed(g); }
CPP
refuse 'function or proposition comparison' <<'CPP'
law bad(@Type A,@Pi(@N k){@Fn<A,A>} f,@N n) proves(f(n)==f(n));
CPP
refuse kernel-rejection <<'CPP'
law bad(@Family(@N i){@Type} F,@Family(@N i){@Type} G,@Pi(@N k){@Fn<F(k),G(k)>} f,
    @N n,@N m,F(m) a) proves(exists(G(n) y){true});
CPP

# SCHEMA-022,026. Both applications must be total in the same scope.
cat > reapplied.cpp <<'CPP'
law image(@Type A,@Type B,@Type C,@Fn<A,@Fn<B,C>> f,A a,B b) proves(exists(C c){true});
law inner(@Type A,@Type B,@Type C,@Type D,@Fn<A,@Fn<B,C>> f,@Fn<C,D> g,A a,B b)
    proves(exists(D d){true});
law triple(@Type A,@Type B,@Type C,@Type D,@Fn<A,@Fn<B,@Fn<C,D>>> f,A a,B b,C c)
    proves(exists(D d){true});
law multiple(@Type A,@Type B,@Type C,@Type D,@Fn<A,@Fn<B,C,D>> f,A a,B b,C c)
    proves(exists(D d){true});
@structure Action(@Type A,@Type B,@Type C) { @Fn<A,@Fn<B,C>> act; }
law operation(@Type A,@Type B,@Type C,@Instance<Action<A,B,C>> d,A a,B b)
    proves(exists(C c){true});
law paired(@Type A,@Type B,@Type C,@Fn<A,@Fn<B,C>> f,@Sigma(A x){B} p)
    proves(exists(C c){true});
law needs(@Type T) expects(exists(T x){true}) proves(true);
CPP
"$cppl" -std=c++20 -c reapplied.cpp -o reapplied.o --cppl-emit-interface=reapplied.cppli
cp reapplied.cpp reapplied-use.cpp
cat >> reapplied-use.cpp <<'CPP'
law use(@Type A,@Type B,@Type C,@Fn<A,@Fn<B,C>> f,A a,B b)
    proves(true) { exact needs(C); }
law reordered(@Type A,@Type B,@Type C,@Fn<A,@Fn<B,C>> f,B b,A a)
    proves(exists(C c){true}) { exact image(f,a,b); }
CPP
"$cppl" -std=c++20 -fsyntax-only reapplied-use.cpp --cppl-import-interface=reapplied.cppli \
    --cppl-emit-evidence=reapplied.ev
"$recheck" reapplied.ev > reapplied.log
grep -Fq '9 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 9 obligations' reapplied.log
test "$(grep -c 'typed Law imported from .*reapplied.cppli' reapplied.ev)" = 7
test "$(grep -c '(reapply ' reapplied.ev)" = 7
grep -Fq '(reapply 1 (reapply 1 (call 4 (ref 5)) (ref 6)) (ref 7))' reapplied.ev
grep -Fq '(reapply 2 (call 4 (ref 5)) (ref 6) (ref 7))' reapplied.ev
grep -Fq '(reapply 1 (invoke 3 (field_at 0) (ref 4)) (ref 5))' reapplied.ev
grep -Fq '(reapply 1 (call 3 (fst 0 (ref 4))) (snd 0 (ref 4)))' reapplied.ev
grep -Fq '(supply 0 (forall_elim 6 ' reapplied.ev
grep -Fq '(forall_elim 0 ' reapplied.ev
sed 's/(reapply 2 (call 4/(reapply 1 (call 4/' reapplied.ev > wrong-return-arity.ev
reject_artifact reapplied.ev wrong-return-arity.ev wrong-return-arity.log
sed 's/(ref 6) (ref 7)/(ref 7) (ref 6)/' reapplied.ev > wrong-return-input.ev
reject_artifact reapplied.ev wrong-return-input.ev wrong-return-input.log
refuse kernel-rejection <<'CPP'
law absentFirst(@Type A,@Type B,@Type C,@Fn<A,@Fn<B,C>> f,B b) proves(exists(C c){true});
CPP
refuse kernel-rejection <<'CPP'
law absentLast(@Type A,@Type B,@Type C,@Fn<A,@Fn<B,C>> f,A a) proves(exists(C c){true});
CPP
refuse kernel-rejection <<'CPP'
law missingFact(@Type A,@Type B,@Type C,@Fn<A,@Fn<B,C>> f,A a,B b,@Fn<C,@Prop> q)
    proves(exists(C c){q(c)});
CPP

# SCHEMA-023,026. A field supplies its value, never a proof of its laws.
cat > dictionary-values.cpp <<'CPP'
@structure Point(@Type T) { T elem; }
law member(@Type A,@Instance<Point<A>> d) proves(exists(A x){true});
@structure Action(@Type A,@Type B) { @Fn<A,B> act; }
law map(@Type A,@Type B,@Instance<Action<A,B>> d,A a) proves(exists(B y){true});
law via(@Type A,@Type B,@Fn<A,B> f,@Instance<Point<A>> d) proves(exists(B y){true});
@structure Builder(@Level u,@Type<u> A,@Type<u> B) { A seed; @Fn<A,A,B> make; }
law build(@Level u,@Type<u> A,@Type<u> B,@Instance<Builder<u,A,B>> d) proves(exists(B x){true});
@structure Pick(@Type T) { T a; T b; }
law choose(@Type T,@Instance<Pick<T>> d,@Fn<T,@Prop> p) expects(forall(T x){p(x)}) proves(exists(T x){p(x)});
law reversed(@Type A,@Type B,@Instance<Action<B,A>> d,B b) proves(exists(A x){true});
law needs(@Type T,@Fn<T,@Prop> p) expects(exists(T x){p(x)}) proves(true);
CPP
"$cppl" -std=c++20 -c dictionary-values.cpp -o dictionary-values.o --cppl-emit-interface=dictionary-values.cppli
cp dictionary-values.cpp dictionary-use.cpp
cat >> dictionary-use.cpp <<'CPP'
law useMember(@Type T,@Instance<Point<T>> d,@Fn<T,@Prop> p)
    expects(forall(T x){p(x)}) proves(true) { exact needs(p); }
law useMap(@Type A,@Type B,@Instance<Action<A,B>> d,A v) proves(exists(B y){true}) { exact map(d,v); }
CPP
"$cppl" -std=c++20 -fsyntax-only dictionary-use.cpp --cppl-import-interface=dictionary-values.cppli \
    --cppl-emit-evidence=dictionary-values.ev
"$recheck" dictionary-values.ev > dictionary-values.log
grep -Fq '9 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 9 obligations' dictionary-values.log
test "$(grep -c 'typed Law imported from .*dictionary-values.cppli' dictionary-values.ev)" = 7
test "$(grep -c '(supply 0 (direct 0)' dictionary-values.ev)" = 6
grep -Fq '(invoke 3 (field_at 1) (member 3 (field_at 0)) (member 3 (field_at 0)))' dictionary-values.ev
grep -Fq '(supply 0 (forall_elim 6 ' dictionary-values.ev
grep -Fq '(forall_elim 1 ' dictionary-values.ev
sed 's/(invoke 3 (field_at 1)/(invoke 3 (field_at 0)/' dictionary-values.ev > wrong-operation.ev
reject_artifact dictionary-values.ev wrong-operation.ev wrong-operation.log
sed 's/(member 1 (field_at 0)/(member 0 (field_at 0)/' dictionary-values.ev > lost-dictionary.ev
reject_artifact dictionary-values.ev lost-dictionary.ev lost-dictionary.log
refuse kernel-rejection <<'CPP'
@structure Action(@Type A,@Type B) { @Fn<A,B> act; }
law missing(@Type A,@Type B,@Instance<Action<A,B>> d) proves(exists(B y){true});
CPP
refuse kernel-rejection <<'CPP'
@structure Point(@Type T) { T elem; }
law unrelated(@Type A,@Type B,@Instance<Point<A>> d) proves(exists(B y){true});
CPP
refuse kernel-rejection <<'CPP'
@structure Point(@Type T) { T elem; }
law unjustified(@Type A,@Instance<Point<A>> d,@Fn<A,@Prop> p) proves(exists(A y){p(y)});
CPP

# SCHEMA-009,026,030. Only the matching receiver supplies the second field.
cat > projected.cpp <<'CPP'
law image(@Type A,@Type B,@Fn<A,B> f,@Sigma(A x){@N} p) proves(exists(B y){true});
law second(@Type A,@Type B,@Fn<A,B> f,@Sigma(@N i){A} p) proves(exists(B y){true});
law dependent(@Family<@N> F,@Family<@N> G,@Pi(@N k,F(k) a){G(k)} f,@Sigma(@N j){F(j)} s)
    proves(exists(G(fst(s)) y){true});
law restrict(@Type T,@Fn<@Z,T> f,@Subtype(@Z x){x==x} s) proves(exists(T y){true});
law viaIndex(@Family<@N> F,@Pi(@N k){F(k)} f,@N n,@Fin<n> i) proves(exists(F(value(i)) y){true});
law viaLength(@Family<@N> F,@Pi(@N k){F(k)} f,@Seq<@Z> s) proves(exists(F(size(s)) y){true});
law choose(@Family<@N> F,@Family<@N> G,@Pi(@N k,F(k) a){G(k)} f,
    @Sigma(@N j){F(j)} s,@Sigma(@N i){F(i)} t) proves(exists(G(fst(t)) y){true});
law needs(@Type T,@Fn<T,@Prop> p) expects(exists(T x){p(x)}) proves(true);
CPP
"$cppl" -std=c++20 -c projected.cpp -o projected.o --cppl-emit-interface=projected.cppli
cp projected.cpp projected-use.cpp
cat >> projected-use.cpp <<'CPP'
law throughPair(@Type A,@Type B,@Fn<A,B> f,@Fn<B,@Prop> p,@Sigma(A x){@N} s)
    expects(forall(B y){p(y)}) proves(true) { exact needs(p); }
law forwarded(@Family<@N> X,@Family<@N> Y,@Pi(@N i,X(i) x){Y(i)} g,@Sigma(@N j){X(j)} p)
    proves(exists(Y(fst(p)) x){true}) { exact dependent(X,Y,g,p); }
CPP
"$cppl" -std=c++20 -fsyntax-only projected-use.cpp --cppl-import-interface=projected.cppli \
    --cppl-emit-evidence=projected.ev
"$recheck" projected.ev > projected.log
grep -Fq '10 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 10 obligations' projected.log
test "$(grep -c 'typed Law imported from .*projected.cppli' projected.ev)" = 8
test "$(grep -c '(supply 0 (direct 0)' projected.ev)" = 7
grep -Fq '(call 2 (fst 0 (ref 4)) (snd 0 (ref 4)))' projected.ev
grep -Fq '(supply 0 (forall_elim 7 ' projected.ev
grep -Fq '(forall_elim 2 ' projected.ev
sed 's/(snd 0 (ref 4))/(snd 0 (ref 3))/' projected.ev > other-field.ev
reject_artifact projected.ev other-field.ev other-field.log
sed 's/(size 0 (ref 2))/(size 1 (ref 2))/' projected.ev > other-size.ev
reject_artifact projected.ev other-size.ev other-size.log
refuse kernel-rejection <<'CPP'
law wrong(@Family<@N> F,@Family<@N> G,@Pi(@N k,F(k) a){G(k)} f,
    @N n,@Sigma(@N j){F(j)} s) proves(exists(G(n) y){true});
CPP
refuse kernel-rejection <<'CPP'
law noRead(@Type T,@Type U,@Fn<T,U> f,@Seq<T> xs) proves(exists(U y){true});
CPP

# SCHEMA-004, SCHEMA-009, SCHEMA-026. Total calls absent from the source formula.
cat > supplied.cpp <<'CPP'
law inhabit(@Type A,@Type B,@Fn<A,B> f,A x) proves(exists(B y){true});
law dependent(@Family<@N> F,@Pi(@N k){F(k)} f) proves(forall(@N i){exists(F(i) x){true}});
law binary(@Type A,@Type B,@Type C,@Fn<A,B,C> f,B b,A a) proves(exists(C x){true});
law step(@Family<@N> F,@Family<@N> G,@Pi(@N k,F(k) a){G(k)} f,@N n,F(n) x) proves(exists(G(n) y){true});
law image(@Type A,@Type B,@Fn<A,B> f,@Fn<B,@Prop> p,A x) expects(forall(B y){p(y)}) proves(exists(B y){p(y)});
law compose(@Type A,@Type B,@Type C,@Fn<A,B> f,@Fn<B,C> g,A x) proves(exists(C y){true});
law reverseChain(@Type A,@Type B,@Type C,@Fn<B,C> g,@Fn<A,B> f,A x) proves(exists(C y){true});
law closed(@Type T,@Fn<@N,T> f) proves(exists(T x){true});
law need(@Type A,@Fn<A,@Prop> p) expects(exists(A a){p(a)}) proves(true);
CPP
"$cppl" -std=c++20 -c supplied.cpp -o supplied.o --cppl-emit-interface=supplied.cppli
cp supplied.cpp supplied-use.cpp
cat >> supplied-use.cpp <<'CPP'
law needImage(@Type A,@Type B,@Fn<A,B> f,@Fn<B,@Prop> p,A a)
    expects(forall(B b){p(b)}) proves(true) { exact need(p); }
law forwarded(@Family<@N> G,@Pi(@N k){G(k)} g)
    proves(forall(@N j){exists(G(j) y){true}}) { exact dependent(G,g); }
CPP
"$cppl" -std=c++20 -fsyntax-only supplied-use.cpp --cppl-import-interface=supplied.cppli \
    --cppl-emit-evidence=supplied.ev --cppl-emit-projection=supplied.ii
"$recheck" supplied.ev > supplied.log
grep -Fq '11 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 11 obligations' supplied.log
test "$(grep -c 'typed Law imported from .*supplied.cppli' supplied.ev)" = 9
test "$(grep -c '(supply 0 (direct 0)' supplied.ev)" = 8
grep -Fq '(supply 0 (forall_elim 8 ' supplied.ev
grep -Fq '(forall_elim 1 ' supplied.ev
grep -Fq '(call 4 (call 3 (ref 5)))' supplied.ev
grep -Fq '(call 2 (ref 3) (ref 4))' supplied.ev
if grep -Eq 'needImage|reverseChain|@Pi' supplied.ii; then exit 1; fi
sed '7s/(call 1 (ref 2))/(call 1 (ref 3))/' supplied.ev > supplied-escape.ev
reject_artifact supplied.ev supplied-escape.ev supplied-escape.log
sed '9s/(call 2 (ref 3) (ref 4))/(call 2 (ref 4) (ref 3))/' supplied.ev > supplied-swap.ev
reject_artifact supplied.ev supplied-swap.ev supplied-swap.log
sed 's/(supply 0 (forall_elim 8 /(supply 0 (forall_elim 7 /' supplied.ev > supplied-use.ev
reject_artifact supplied.ev supplied-use.ev supplied-use.log
refuse 'kernel-rejection' <<'CPP'
law noInput(@Type A,@Type B,@Fn<A,B> f) proves(exists(B y){true});
CPP
refuse 'kernel-rejection' <<'CPP'
law cycle(@Type A,@Type B,@Fn<A,B> f,@Fn<B,A> g) proves(exists(B y){true});
CPP
refuse 'kernel-rejection' <<'CPP'
law unmet(@Type A,@Type B,@Fn<A,B> f,@Fn<B,@Prop> p,A x) proves(exists(B y){p(y)});
CPP
refuse 'kernel-rejection' <<'CPP'
law missingFiber(@Family<@N> F,@Family<@N> G,@Pi(@N k,F(k) a){G(k)} f,@N n,@N m,F(m) x)
    proves(exists(G(n) y){true});
CPP

# EXISTS-005, SCHEMA-026. Conjunctive premises retain separate witnesses.
cat > packed.cpp <<'CPP'
law packed(@Type T,@Prop R,@Fn<T,@Prop> p) expects(R && (exists(T x){p(x)}),forall(T x){p(x) ==> !R}) proves(false);
law doublePack(@Type T,@Fn<T,@Prop> p,@Fn<T,@Prop> q) expects((exists(T x){p(x)}) && (exists(T y){q(y)})) proves(exists(T x,T y){p(x) && q(y)});
law arrowPack(@Type T,@Fn<T,@Prop> p,@Fn<T,@Prop> q) proves(((exists(T x){p(x)}) && (forall(T x){p(x) ==> q(x)})) ==> (exists(T y){q(y)}));
law fiberPack(@Family<@N> F,@Pi(@N k,F(k) a){@Prop} p)
    expects(exists(@N k){true && (exists(F(k) a){p(k,a)})})
    proves(exists(@N k){exists(F(k) a){true}});
law leftAll(@Type T,@Fn<T,@Prop> p,@Fn<T,@Prop> q)
    expects((forall(T x){p(x) ==> q(x)}) && (exists(T y){p(y)}))
    proves(exists(T z){q(z)});
law requireSome(@Type T,@Fn<T,@Prop> p) expects(exists(T x){p(x)}) proves(true);
law usePack(@Type A,@Fn<A,@Prop> q,@Prop P)
    expects(P && (exists(A a){q(a)})) proves(true) { exact requireSome(q); }
law viaPack(@Type A,@Fn<A,@Prop> p,@Fn<A,@Prop> q)
    expects((exists(A a){p(a)}) && (forall(A a){p(a) ==> q(a)})) proves(true) { exact requireSome(q); }
CPP
"$cppl" -std=c++20 -fsyntax-only packed.cpp --cppl-emit-evidence=packed.ev --cppl-emit-projection=packed.ii
"$recheck" packed.ev > packed.log
grep -Fq '8 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 8 obligations' packed.log
test "$(grep -c '(forall_elim 5 ' packed.ev)" = 2
test "$(grep -c '(unpack 0 (direct 0))' packed.ev)" = 5
grep -Fq '(unpack 0 (forall_elim 5 ' packed.ev
if grep -Eq 'fiberPack|doublePack|usePack' packed.ii; then exit 1; fi
sed '7s/(ref 4)/(ref 3)/' packed.ev > shared-witness.ev
reject_artifact packed.ev shared-witness.ev shared-witness.log
sed 's/(unpack 0 (forall_elim 5 /(unpack 0 (forall_elim 4 /' packed.ev > packed-use.ev
reject_artifact packed.ev packed-use.ev packed-use.log
refuse 'kernel-rejection' <<'CPP'
law shared(@Type T,@Fn<T,@Prop> p,@Fn<T,@Prop> q)
    expects((exists(T x){p(x)}) && (exists(T y){q(y)})) proves(exists(T x){p(x) && q(x)});
CPP
refuse 'kernel-rejection' <<'CPP'
law escapePack(@Type T,@Fn<T,@Prop> p,T a) expects(true && (exists(T x){p(x)})) proves(p(a));
CPP
refuse 'kernel-rejection' <<'CPP'
law alternativePack(@Type T,@Fn<T,@Prop> p)
    expects(true && (true || (exists(T x){p(x)}))) proves(exists(T y){p(y)});
CPP
refuse 'kernel-rejection' <<'CPP'
law vacuousPack(@Type T,@Fn<T,@Prop> p)
    expects(true && (false ==> (exists(T x){p(x)}))) proves(exists(T y){p(y)});
CPP

# SCHEMA-009, SCHEMA-026. Pair projections in the common telescope.
cat > pairs.cpp <<'CPP'
law first(@Type T,@Sigma(T x){@N} p) proves(exists(T x){true});
law second(@Family<@N> F,@Sigma(@N i){F(i)} p) proves(exists(F(fst(p)) x){true});
law paired(@Family<@N> F,@Sigma(@N i){F(i)} p) proves(exists(@N i){exists(F(i) x){true}});
law specialize(@Type T,@Fn<T,@Prop> q,@Sigma(T x){T} p) expects(forall(T x){q(x)}) proves(q(snd(p)));
law hidden(@Type T,@Fn<T,@Prop> q,@Sigma(T x){T} p) expects(q(fst(p))) proves(exists(T x){q(x)});
law fiber(@Sigma(@N i){@Fin<i>} p) proves(exists(@Fin<fst(p)> j){true});
law pairedUse(@Family<@N> G,@Sigma(@N j){G(j)} s)
    proves(exists(@N j){exists(G(j) y){true}}) { exact paired(G,s); }
law needsSome(@Type T,@Fn<T,@Prop> q) expects(exists(T x){q(x)}) proves(true);
CPP
"$cppl" -std=c++20 -c pairs.cpp -o pairs.o --cppl-emit-interface=pairs.cppli
cp pairs.cpp pairs-use.cpp
cat >> pairs-use.cpp <<'CPP'
law viaPair(@Type A,@Fn<A,@Prop> r,@Sigma(A a){A} s)
    expects(r(snd(s))) proves(true) { exact needsSome(r); }
CPP
"$cppl" -std=c++20 -fsyntax-only pairs-use.cpp --cppl-import-interface=pairs.cppli \
    --cppl-emit-evidence=pairs.ev --cppl-emit-projection=pairs.ii
"$recheck" pairs.ev > pairs.log
grep -Fq '9 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 9 obligations' pairs.log
test "$(grep -c 'typed Law imported from .*pairs.cppli' pairs.ev)" = 8
test "$(grep -c '(components 0 (direct 0))' pairs.ev)" = 6
grep -Fq '(forall_elim 2 ' pairs.ev
grep -Fq '(components 0 (forall_elim 7 ' pairs.ev
if grep -Eq 'pairedUse|viaPair|@Sigma' pairs.ii; then exit 1; fi
sed '6s/(components 0 /(components 1 /' pairs.ev > pairs-ordinal.ev
reject_artifact pairs.ev pairs-ordinal.ev pairs-ordinal.log
sed '8s/(fiber 0 (ref 2))/(fiber 0 (ref 1))/' pairs.ev > pairs-index.ev
reject_artifact pairs.ev pairs-index.ev pairs-index.log
sed 's/(components 0 (forall_elim 7 /(components 0 (forall_elim 6 /' pairs.ev > pairs-edge.ev
reject_artifact pairs.ev pairs-edge.ev pairs-edge.log
refuse 'kernel-rejection' <<'CPP'
law otherIndex(@Family<@N> F,@N n,@Sigma(@N i){F(i)} p) proves(exists(F(n) x){true});
CPP
refuse 'kernel-rejection' <<'CPP'
law otherPair(@Family<@N> F,@Sigma(@N i){F(i)} p,@Sigma(@N j){@N} q)
    proves(exists(F(fst(q)) x){true});
CPP
refuse 'kernel-rejection' <<'CPP'
law wrongSide(@Type T,@Fn<T,@Prop> q,@Sigma(T x){T} p) expects(q(fst(p))) proves(q(snd(p)));
CPP
refuse 'kernel-rejection' <<'CPP'
law noPair(@Type A,@Type B,@Sigma(A x){A} p) proves(exists(B y){true});
CPP

# SCHEMA-010, SCHEMA-026. Empty fibers at a symbolic bound and constant bodies.
cat > symbolic.cpp <<'CPP'
law emptyIf(@N n,@Fn<@Fin<n>,@Prop> p) expects(n==@N(0)) proves(forall(@Fin<n> i){p(i)});
law notHere(@N n,@Fn<@Fin<n>,@Prop> p) expects(@N(0)==n) proves(!(exists(@Fin<n> i){p(i)}));
law emptyIff(@N n,@Fn<@Fin<n>,@Prop> p) expects(n==@N(0)) proves((forall(@Fin<n> i){p(i)}) <==> true);
law notSome(@N n,@Fn<@Fin<n>,@Prop> p) expects(n==@N(0)) proves((exists(@Fin<n> i){p(i)}) <==> false);
law chain(@N m,@N n,@Fn<@Fin<n>,@Prop> p) expects(m==@N(0),n==m) proves(forall(@Fin<n> i){p(i)});
law uninhabited(@N n) proves((forall(@Fin<n> i){false}) <==> (n==@N(0)));
law inhabited(@N n) proves((exists(@Fin<n> i){true}) <==> (@N(0)<n));
law constant(@Prop P,@N n) proves((exists(@Fin<n> i){P}) <==> (@N(0)<n && P));
law universal(@Prop P,@N n) proves((forall(@Fin<n> i){P}) <==> (n==@N(0) || P));
law nested(@N n,@Fn<@Fin<n>,@Prop> p) proves((n==@N(0)) ==> (forall(@Fin<n> i){p(i)}));
law noIndices(@N n,@Fn<@Fin<n>,@Prop> p) expects(n<=@N(0)) proves(!(exists(@Fin<n> i){p(i)}));
law existsImplies(@N n,@Fn<@Fin<n>,@Prop> p) expects(exists(@Fin<n> i){p(i)}) proves(@N(0)<n);
law shifted(@N n,@Fn<@N,@Prop> p) proves((forall(@Fin<n> i){forall(@N j){p(j)}}) <==> (n==@N(0) || (forall(@N j){p(j)})));
law existsGiven(@Prop P,@N n,@Fn<@Fin<n>,@Prop> p) expects(exists(@Fin<n> i){p(i)},n==@N(0)) proves(P);
law zeroCall(@Fn<@N,@N> f,@N n,@Fn<@Fin<f(n)>,@Prop> p) expects(f(n)==@N(0)) proves(forall(@Fin<f(n)> i){p(i)});
law dependent(@N n,@Pi(@N k,@Fin<k> i){@Prop} p) proves(forall(@N k){(k==@N(0)) ==> (forall(@Fin<k> i){p(k,i)})});
law needAll(@N n,@Fn<@Fin<n>,@Prop> p) expects(forall(@Fin<n> i){p(i)}) proves(true);
law needEmpty(@Prop P,@N n) expects(forall(@Fin<n> i){P}) proves(true);
law needEvery(@Type T,@Fn<T,@Prop> p) expects(forall(T i){p(i)}) proves(true);
CPP
"$cppl" -std=c++20 -c symbolic.cpp -o symbolic.o --cppl-emit-interface=symbolic.cppli
cp symbolic.cpp symbolic-use.cpp
cat >> symbolic-use.cpp <<'CPP'
law useZero(@N m,@Fn<@Fin<m>,@Prop> q) expects(m==@N(0))
    proves(forall(@Fin<m> j){q(j)}) { exact emptyIf(m,q); }
law useAll(@N m,@Fn<@Fin<m>,@Prop> q) expects(m==@N(0))
    proves(true) { exact needAll(m,q); }
law indirect(@Prop Q,@N m) expects(m==@N(0)) proves(true) { exact needEmpty(Q,m); }
law useEvery(@N n,@Fn<@Fin<n>,@Prop> p) expects(n==@N(0)) proves(true) { exact needEvery(p); }
CPP
"$cppl" -std=c++20 -fsyntax-only symbolic-use.cpp --cppl-import-interface=symbolic.cppli \
    --cppl-emit-evidence=symbolic.ev --cppl-emit-projection=symbolic.ii
"$recheck" symbolic.ev > symbolic.log
grep -Fq '23 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 23 obligations' symbolic.log
test "$(grep -c 'typed Law imported from .*symbolic.cppli' symbolic.ev)" = 19
test "$(grep -c '(finite 0 (direct 0))' symbolic.ev)" = 16
grep -Fq '(forall_elim 0 (d' symbolic.ev
grep -Fq '(finite 0 (forall_elim 16 (d' symbolic.ev
grep -Fq '(finite 0 (forall_elim 17 (d' symbolic.ev
grep -Fq '(finite 0 (forall_elim 18 (d' symbolic.ev
if grep -Eq 'useZero|needAll|@Fin' symbolic.ii; then exit 1; fi
sed '6s/(finite 0 /(finite 1 /' symbolic.ev > symbolic-ordinal.ev
reject_artifact symbolic.ev symbolic-ordinal.ev symbolic-ordinal.log
sed '6s/(all 0 /(some 0 /' symbolic.ev > symbolic-quantifier.ev
reject_artifact symbolic.ev symbolic-quantifier.ev symbolic-quantifier.log
sed 's/(finite 0 (forall_elim 16 /(finite 0 (forall_elim 15 /' symbolic.ev > symbolic-use.ev
reject_artifact symbolic.ev symbolic-use.ev symbolic-use.log
cat > unit-bound.cpp <<'CPP'
law oneLower(@Prop P,@N n) proves((exists(@Fin<n> i){P}) <==> (@N(1)<=n && P));
law oneUpper(@N n,@Fn<@Fin<n>,@Prop> p) expects(n<@N(1)) proves(forall(@Fin<n> i){p(i)});
law underOne(@Pi(@N k,@Fin<k> i){@Prop} p) proves(forall(@N k){(k<@N(1)) ==> (forall(@Fin<k> i){p(k,i)})});
law needsAll(@N n,@Fn<@Fin<n>,@Prop> p) expects(forall(@Fin<n> i){p(i)}) proves(true);
law viaOne(@N m,@Fn<@Fin<m>,@Prop> q) expects(m<@N(1)) proves(true) { exact needsAll(m,q); }
CPP
"$cppl" -std=c++20 -fsyntax-only unit-bound.cpp --cppl-emit-evidence=unit-bound.ev
"$recheck" unit-bound.ev > unit-bound.log
grep -Fq '5 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 5 obligations' unit-bound.log
test "$(grep -c '(finite_unit 0 (direct 0))' unit-bound.ev)" = 3
grep -Fq '(finite_unit 0 (forall_elim 3 ' unit-bound.ev
sed '6s/(nat_lit 1)/(nat_lit 2)/' unit-bound.ev > unit-two.ev
reject_artifact unit-bound.ev unit-two.ev unit-two.log
refuse 'kernel-rejection' <<'CPP'
law twoUpper(@N n,@Fn<@Fin<n>,@Prop> p) expects(n<@N(2)) proves(forall(@Fin<n> i){p(i)});
CPP
refuse 'kernel-rejection' <<'CPP'
law twoLower(@Prop P,@N n) proves((exists(@Fin<n> i){P}) <==> (@N(2)<=n && P));
CPP
refuse 'kernel-rejection' <<'CPP'
law needAll(@N n,@Fn<@Fin<n>,@Prop> p) expects(forall(@Fin<n> i){p(i)}) proves(true);
law missing(@N m,@Fn<@Fin<m>,@Prop> q) proves(true) { exact needAll(m,q); }
CPP
refuse 'kernel-rejection' <<'CPP'
law needEmpty(@Prop P,@N n) expects(forall(@Fin<n> i){P}) proves(true);
law wrongBound(@Prop Q,@N m,@N n) expects(n==@N(0)) proves(true) { exact needEmpty(Q,m); }
CPP
refuse 'kernel-rejection' <<'CPP'
law needEvery(@Type T,@Fn<T,@Prop> p) expects(forall(T i){p(i)}) proves(true);
law inhabitedType(@N n,@Fn<@Fin<n>,@Prop> p) expects(@N(0)<n) proves(true) { exact needEvery(p); }
CPP
refuse 'kernel-rejection' <<'CPP'
law noBound(@N n,@Fn<@Fin<n>,@Prop> p) proves((forall(@Fin<n> i){p(i)}) <==> true);
CPP
refuse 'kernel-rejection' <<'CPP'
law below(@N n) proves((forall(@Fin<n> i){forall(@Fin<value(i)> j){false}}) <==> (n==@N(0)));
CPP
refuse 'kernel-rejection' <<'CPP'
law signedBound(@N n,@Z z) expects((forall(@Fin<n> i){false}) <==> (n==@N(0)),z!=@Z(0)) proves(@Z(0)<z);
CPP
refuse 'kernel-rejection' <<'CPP'
law dropped(@N n) proves((exists(@Fin<n> i){false}) <==> (@N(0)<n));
CPP
refuse 'kernel-rejection' <<'CPP'
law shadow(@N n,@N m,@Fn<@Fin<n>,@Prop> p) expects(m==@N(0)) proves(forall(@Fin<n> i){p(i)});
CPP
refuse 'kernel-rejection' <<'CPP'
law depBound(@N n) proves((forall(@Fin<n> i){exists(@Fin<value(i)> j){true}}) <==> true);
CPP
refuse 'kernel-rejection' <<'CPP'
law nonempty(@N n) expects(@N(0)<n) proves(forall(@Fin<n> i){false});
CPP
refuse "[kernel-rejection]: mathematical declaration 'noP': typed Law is not proven (expected a scalar observation)" <<'CPP'
law noP(@Prop P,@N n) expects(@N(0)<n) proves(exists(@Fin<n> i){P});
CPP

# EXISTS-003, EXISTS-004, SCHEMA-010, SCHEMA-026, SCHEMA-068.
cat > finite-proof.cpp <<'CPP'
law fresh(@N n,@Fin<n> x,@Fin<n> y) expects(two : @N(2)<n)
    proves(exists(@Fin<n> j){value(j)!=value(x) && value(j)!=value(y)});
law other(@N n,@Fin<n> x) expects(one : @N(1)<n)
    proves(exists(@Fin<n> i){value(x)!=value(i)});
law fromLimit(@N n) expects(positive : @N(0)<n)
    proves(exists(@Fin<n> i){value(i)==@N(0)});
law inside() proves(exists(@Fin<@N(2)> i){value(i)==@N(1)});
law origin(@N n) expects(@N(0)<n) proves(exists(@Fin<n> i){value(i)==@N(0)});
law reverse(@N n,@Fin<n> x) expects(@N(1)<n) proves(exists(@Fin<n> i){value(i)!=value(x)});
CPP
"$cppl" -std=c++20 -c finite-proof.cpp -o finite-proof.o --cppl-emit-interface=finite-proof.cppli
cp finite-proof.cpp finite-index.cpp
cat >> finite-index.cpp <<'CPP'
law reused(@N m,@Fin<m> a,@Fin<m> b) expects(m>@N(2))
    proves(exists(@Fin<m> j){value(j)!=value(b) && value(j)!=value(a)}) { exact fresh(m,b,a); }
CPP
"$cppl" -std=c++20 -fsyntax-only finite-index.cpp --cppl-import-interface=finite-proof.cppli \
    --cppl-emit-evidence=finite-index.ev
"$recheck" finite-index.ev > finite-index.log
grep -Fq '7 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 7 obligations' finite-index.log
test "$(grep -c 'typed Law imported from .*finite-proof.cppli' finite-index.ev)" = 6
test "$(grep -c '(exists_intro ' finite-index.ev)" = 6
grep -Fq '(exists_intro (int 0 s) (prim select 0 s' finite-index.ev
grep -Fq '(forall_elim 0 (d' finite-index.ev
sed '6s/(lit 0 s 2) (lit 0 s 1)) (lit 0 s 0)) (and (and/(lit 0 s 1) (lit 0 s 1)) (lit 0 s 0)) (and (and/' finite-index.ev > forged-finite.ev
reject_artifact finite-index.ev forged-finite.ev forged-finite.log
sed '6s/(fin 0 (ref 0))/(fin 0 (ref 1))/' finite-index.ev > changed-finite.ev
reject_artifact finite-index.ev changed-finite.ev changed-finite.log
refuse 'kernel-rejection' <<'CPP'
law noRoom(@N n,@Fin<n> x,@Fin<n> y) expects(@N(1)<n) proves(exists(@Fin<n> j){value(j)!=value(x) && value(j)!=value(y)});
CPP
refuse 'kernel-rejection' <<'CPP'
law past(@N n) expects(h : @N(0)<n) proves(exists(@Fin<n> i){value(i)==n});
CPP
refuse 'kernel-rejection' <<'CPP'
law negative(@N n) expects(h : @N(0)<n) proves(exists(@Fin<n> i){toInt(value(i)) == -@Z(1)});
CPP
refuse 'expected scalar finite index property' <<'CPP'
law hidden(@N n,@Fn<@Fin<n>,@Prop> p) expects(@N(0)<n) proves(exists(@Fin<n> i){p(i)});
CPP
grep -Fq '[kernel-rejection]' error

# EXISTS-003, EXISTS-004, SCHEMA-010, SCHEMA-026, SCHEMA-068.
cat > index-proof.cpp <<'CPP'
law freshNatural(@N n,@Fin<n> x,@Fin<n> y) expects(two : @N(2)<n)
    proves(exists(@N j){j<n && (j!=value(x) && j!=value(y))});
law otherNatural(@N n,@Fin<n> x) expects(one : @N(1)<n)
    proves(exists(@N i){i<n && value(x)!=i});
law fromLimitNatural(@N n) expects(positive : @N(1)<n)
    proves(exists(@N i){i<n && i==@N(1)});
law insideNatural(@Fin<@N(2)> x) proves(exists(@N i){i<@N(2) && value(x)!=i});
law successorNatural(@N n,@Fin<n> x) proves(exists(@N i){i==value(x)+@N(1)});
law reverseNatural(@N n,@Fin<n> x) expects(@N(1)<n) proves(exists(@N i){i<n && i!=value(x)});
CPP
"$cppl" -std=c++20 -c index-proof.cpp -o index-proof.o --cppl-emit-interface=index-proof.cppli
cp index-proof.cpp index-use.cpp
cat >> index-use.cpp <<'CPP'
law reusedNatural(@N m,@Fin<m> a,@Fin<m> b) expects(m>@N(2))
    proves(exists(@N j){j<m && (j!=value(b) && j!=value(a))}) { exact freshNatural(m,b,a); }
CPP
"$cppl" -std=c++20 -fsyntax-only index-use.cpp --cppl-import-interface=index-proof.cppli \
    --cppl-emit-evidence=index-use.ev
"$recheck" index-use.ev > index-use.log
grep -Fq '7 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 7 obligations' index-use.log
test "$(grep -c 'typed Law imported from .*index-proof.cppli' index-use.ev)" = 6
test "$(grep -c '(exists_intro ' index-use.ev)" = 6
grep -Fq '(exists_intro (int 0 s) (prim select 0 s' index-use.ev
grep -Fq '(forall_elim 0 (d' index-use.ev
sed '6s/(lit 0 s 2) (lit 0 s 1)) (lit 0 s 0)) (and (eq/(lit 0 s 1) (lit 0 s 1)) (lit 0 s 0)) (and (eq/' index-use.ev > forged-index.ev
reject_artifact index-use.ev forged-index.ev forged-index.log
sed '6s/(fin 0 (ref 0))/(fin 0 (ref 1))/' index-use.ev > changed-bound.ev
reject_artifact index-use.ev changed-bound.ev changed-bound.log
refuse 'kernel-rejection' <<'CPP'
law noRoomNatural(@N n,@Fin<n> x,@Fin<n> y) expects(@N(1)<n) proves(exists(@N j){j<n && (j!=value(x) && j!=value(y))});
CPP
refuse 'kernel-rejection' <<'CPP'
law pastNatural(@N n) expects(h : @N(0)<n) proves(exists(@N i){i<n && i==n});
CPP
refuse 'kernel-rejection' <<'CPP'
law negativeNatural(@N n) expects(h : @N(0)<n) proves(exists(@N i){toInt(i) == -@Z(1)});
CPP
refuse 'expected scalar natural witness property' <<'CPP'
law hiddenNatural(@N n,@Fn<@N,@Prop> p) expects(@N(0)<n) proves(exists(@N i){i<n && p(i)});
CPP
grep -Fq '[kernel-rejection]' error

# A fact at every index supplies the predicate, never the witness or its range.
cat > selector.cpp <<'CPP'
law allFit(@N n,@Fn<@Fin<n>,@Prop> p) expects(@N(0)<n, forall(@Fin<n> i){p(i)})
    proves(exists(@Fin<n> j){p(j)});
law bothFit(@N n,@Fn<@Fin<n>,@Prop> p,@Fin<n> x,@Fin<n> y)
    expects(@N(2)<n, forall(@Fin<n> i){p(i)})
    proves(exists(@Fin<n> j){p(j) && value(j)!=value(x) && value(j)!=value(y)});
law allNatural(@N n,@Fn<@N,@Prop> p) expects(@N(0)<n && (forall(@N i){p(i)}))
    proves(exists(@N j){j==n+@N(1) && p(j)});
law nestedFit(@N n,@Fn<@Fin<n>,@Prop> p) expects(@N(1)<n, forall(@Fin<n> i){p(i)})
    proves(forall(@Fin<n> x){exists(@Fin<n> j){p(j) && value(x)!=value(j)}});
law allFive(@N n,@Fn<@Fin<n>,@Prop> p,@Fin<n> a,@Fin<n> b,@Fin<n> c,@Fin<n> d,@Fin<n> e)
    expects(@N(5)<n,forall(@Fin<n> i){p(i)})
    proves(exists(@Fin<n> j){p(j) && value(j)!=value(a) && value(j)!=value(b) && value(j)!=value(c) && value(j)!=value(d) && value(j)!=value(e)});
CPP
"$cppl" -std=c++20 -c selector.cpp -o selector.o --cppl-emit-interface=selector.cppli
cp selector.cpp selected.cpp
cat >> selected.cpp <<'CPP'
law selected(@N n,@Fn<@Fin<n>,@Prop> q) expects(@N(0)<n, forall(@Fin<n> x){q(x)})
    proves(exists(@Fin<n> i){q(i)}) { exact allFit(n,q); }
CPP
"$cppl" -std=c++20 -fsyntax-only selected.cpp --cppl-import-interface=selector.cppli \
    --cppl-emit-evidence=selected.ev --cppl-emit-projection=selected.ii
"$recheck" selected.ev > selected.log
grep -Fq '6 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 6 obligations' selected.log
test "$(grep -c 'typed Law imported from .*selector.cppli' selected.ev)" = 5
grep -Fq '(exists_intro (int 0 s) (lit 0 s 5)' selected.ev
if grep -Eq 'allFit|allFive|nestedFit|@Fin' selected.ii; then exit 1; fi
sed '10s/(exists_intro (int 0 s) (lit 0 s 5)/(exists_intro (int 0 s) (lit 0 s 6)/' selected.ev > forged-selector.ev
reject_artifact selected.ev forged-selector.ev forged-selector.log
refuse kernel-rejection <<'CPP'
law noElement(@N n,@Fn<@Fin<n>,@Prop> p) expects(forall(@Fin<n> i){p(i)})
    proves(exists(@Fin<n> j){p(j)});
CPP
refuse kernel-rejection <<'CPP'
law insufficient(@N n,@Fn<@Fin<n>,@Prop> p,@Fin<n> x,@Fin<n> y,@Fin<n> z)
    expects(@N(2)<n, forall(@Fin<n> i){p(i)})
    proves(exists(@Fin<n> j){p(j) && value(j)!=value(x) && value(j)!=value(y) && value(j)!=value(z)});
CPP

# EXISTS-003, SCHEMA-031. A value from a premise is only a candidate.
cat > applications.cpp <<'CPP'
law givenCall(@N n,@Fn<@N,@Prop> p) expects(p(n+@N(1)))
    proves(exists(@N j){p(j) && n<j});
law shiftedCall(@N n,@Fn<@N,@N> f)
    proves(exists(@N j){j==f(n)+@N(1)});
law fixedCall(@N n,@Fn<@N,@N> f)
    proves(exists(@N j){j==n+@N(1) && f(j)==f(n+@N(1))});
law matching(@N n,@Fn<@N,@N,@Prop> p) expects(p(n+@N(1),n+@N(1)))
    proves(exists(@N j){p(j,j) && j>n});
law supplied(@N n,@Fn<@Fin<n>,@Prop> p,@Fin<n> x)
    expects(p(x)) proves(exists(@Fin<n> j){p(j) && value(j)<n && value(j)<=value(x)});
law sameFiber(@N n,@Fn<@Fin<n>,@N> f,@Fin<n> x)
    proves(exists(@Fin<n> j){value(x)==value(j) && f(j)<=f(x)});
law outerBound(@N n,@Fn<@N,@Fin<n>> f,@N a)
    proves(exists(@Fin<n> j){value(j)==value(f(a)) && value(j)<=value(f(a))});
CPP
"$cppl" -std=c++20 -c applications.cpp -o applications.o --cppl-emit-interface=applications.cppli
cp applications.cpp actuals.cpp
cat >> actuals.cpp <<'CPP'
law earlier(@N n,@Fn<@N,@Prop> p)
    expects(p(n+@N(1))) proves(exists(@N j){p(j) && n<j}) { exact givenCall(n,p); }
CPP
"$cppl" -std=c++20 -fsyntax-only actuals.cpp --cppl-import-interface=applications.cppli \
    --cppl-emit-evidence=actuals.ev --cppl-emit-projection=actuals.ii
"$recheck" actuals.ev > actuals.log
grep -Fq '8 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 8 obligations' actuals.log
test "$(grep -c 'typed Law imported from .*applications.cppli' actuals.ev)" = 7
test "$(grep -c '(exists_intro ' actuals.ev)" = 7
grep -Fq '(forall_elim 0 ' actuals.ev
if grep -Eq 'givenCall|fixedCall|outerBound|@Fin' actuals.ii; then exit 1; fi
sed '6s/(exists_intro (int 0 s) (prim add_wrap 0 s (var 0) (lit 0 s 1))/(exists_intro (int 0 s) (prim add_wrap 0 s (var 0) (lit 0 s 2))/' actuals.ev > shifted-index.ev
reject_artifact actuals.ev shifted-index.ev shifted-index.log
refuse 'kernel-rejection' <<'CPP'
law wrongWitness(@N n,@Fn<@N,@Prop> p) expects(p(n+@N(1)))
    proves(exists(@N j){p(j) && j>n+@N(1)});
CPP
refuse 'kernel-rejection' <<'CPP'
law wrongValue(@N n,@Fn<@N,@N> f)
    proves(exists(@N j){j==n+@N(1) && f(j)==f(n)});
CPP
refuse 'kernel-rejection' <<'CPP'
law impossible(@N n,@Fn<@Fin<n>,@Prop> p,@Fin<n> x) expects(p(x))
    proves(exists(@Fin<n> i){p(i) && value(i)!=value(x)});
CPP
refuse 'expected scalar natural witness property' <<'CPP'
law wrongTuple(@N n,@Fn<@N,@N,@Prop> p) expects(p(n,n+@N(1)))
    proves(exists(@N j){p(j,j) && n<j});
CPP

# FORALL-001, SCHEMA-009, SCHEMA-023, SCHEMA-026, SCHEMA-029, SCHEMA-067.
# The same selection works for arbitrary operations and for actual fields.
cat > algebra.cpp <<'CPP'
law reassociate(@Type T,@Fn<T,T,T> op,T x,T y,T z,T w)
    expects(forall(T a,T b,T c){op(op(a,b),c)==op(a,op(b,c))})
    proves(op(op(op(x,y),z),w)==op(x,op(y,op(z,w))));
law distribute(@Type T,@Fn<T,T,T> add,@Fn<T,T,T> mul,T x,T y,T z)
    expects(forall(T a,T b,T c){mul(a,add(b,c))==add(mul(a,b),mul(a,c))})
    proves(mul(x,add(y,z))==add(mul(x,y),mul(x,z)));
law invert(@Type T,@Fn<T,T,T> op,T e,T x,T y,T z)
    expects(forall(T a,T b,T c){op(op(a,b),c)==op(a,op(b,c))},
            forall(T a){op(e,a)==a},forall(T a){op(a,e)==a},
            op(y,x)==e,op(x,z)==e)
    proves(y==z);
law double_comm(@Type A,@Fn<A,A,A> op,A x,A y,A z,A w)
    expects(forall(A a,A b){op(a,b)==op(b,a)})
    proves(op(op(x,y),op(z,w))==op(op(w,z),op(y,x)));
law composed(@Type A,@Fn<A,A,A> op,A x,A y,A z)
    expects(forall(A a,A b){op(a,b)==op(b,a)},forall(A a){op(a,a)==a})
    proves(op(op(x,x),op(y,z))==op(op(z,y),x));
@structure Algebra(@Level u,@Type<u> A) { @Fn<A,A,A> add; @Fn<A,A,A> mul; }
law distributeDict(@Level u,@Type<u> T,@Instance<Algebra<u,T>> d,T x,T y,T z)
    expects(forall(T a,T b,T c){d.mul(a,d.add(b,c))==d.add(d.mul(a,b),d.mul(a,c))})
    proves(d.mul(x,d.add(y,z))==d.add(d.mul(x,y),d.mul(x,z)));
law dependent(@Family<@N> F, @Pi(@N k,F(k) a,F(k) b){F(k)} op,@N i,F(i) x,F(i) y,F(i) z)
    expects(forall(@N k,F(k) a,F(k) b,F(k) c){op(k,op(k,a,b),c)==op(k,a,op(k,b,c))})
    proves(op(i,op(i,x,y),z)==op(i,x,op(i,y,z)));
law ordering(@Type A,@Type B,@Fn<A,A,@Prop> r,@Fn<B,B,@Prop> s,@Fn<A,B> f,A x,A y,A z,A w,A k,A l)
    expects(forall(A a,A b,A c){r(a,b)&&r(b,c)==>r(a,c)},forall(A a,A b){r(a,b)==>s(f(a),f(b))},r(x,y),r(y,z),r(z,w),r(w,k),r(k,l))
    proves(s(f(x),f(l)));
CPP
"$cppl" -std=c++20 -c algebra.cpp -o algebra.o --cppl-emit-interface=algebra.cppli
cp algebra.cpp use-algebra.cpp
cat >> use-algebra.cpp <<'CPP'
law reuse(@Type T,@Fn<T,T,T> op,T x,T y,T z,T w)
    expects(forall(T a,T b,T c){op(op(a,b),c)==op(a,op(b,c))})
    proves(op(op(op(w,z),y),x)==op(w,op(z,op(y,x)))) { exact reassociate(op,w,z,y,x); }
law addN(@N x,@N y,@N z,@N w)
    proves(((x+y)+z)+w==x+(y+(z+w))) { exact reassociate(@N,lambda(@N a,@N b){a+b},x,y,z,w); }
law commuted(@Type T,@Fn<T,T,@Prop> r,T a,T b,T c,T d,T e,T f)
    expects(forall(T x,T y,T z){r(x,y) && r(y,z) ==> r(x,z)},forall(T x,T y){r(x,y) ==> r(y,x)},
            r(a,b),r(b,c),r(c,d),r(d,e),r(e,f)) proves(r(f,a));
int main() { return 0; }
CPP
"$cppl" -std=c++20 use-algebra.cpp algebra.o --cppl-import-interface=algebra.cppli \
    --cppl-emit-evidence=selected.ev --cppl-emit-projection=selected.ii -o selected
./selected
"$4" -std=c++20 -x c++-cpp-output selected.ii -o selected-native
./selected-native
if grep -Eq 'reassociate|distributeDict|@structure|@Type|@Fn' selected.ii; then exit 1; fi
"$recheck" selected.ev > selected.log
grep -Fq '11 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 11 obligations' selected.log
test "$(grep -c 'typed Law imported from .*algebra.cppli' selected.ev)" = 8
grep -Fq '(focus 0 (forall_elim 0 ' selected.ev
grep -Fq '(via 0 ' selected.ev
grep -Fq '(instance 1 ' selected.ev
"$cppl" -std=c++20 use-algebra.cpp algebra.o --cppl-import-interface=algebra.cppli \
    --cppl-emit-evidence=repeated.ev -o selected
cmp selected.ev repeated.ev
for edit in '6s/(instance 0/(instance 1/' '6s/(via 0/(via 1/' '6s/(via 0 (call 1/(via 0 (call 2/' \
            '6s/(instance 0 (ref 2)/(instance 0 (ref 3)/' '14s/(forall_elim 0/(forall_elim 1/'; do
    sed "$edit" selected.ev > bad-selected.ev
    reject_artifact selected.ev bad-selected.ev bad-selected.log
done

# SCHEMA-006, SCHEMA-015, SCHEMA-016, SCHEMA-018. Expand the same property
# at two distinct operations. Leave contextual identifiers in C++ untouched.
cat > properties.cpp <<'CPP'
constexpr int family(int as) { return as + 1; }
@def assoc(@Type T,@Fn<T,T,T> op) : @Prop =
    forall(T a,T b,T c){op(op(a,b),c)==op(a,op(b,c))};
law grouped(@Type T,@Fn<T,T,T> op,T x,T y,T z,T w)
    expects(assoc(T,op))
    proves(op(op(op(x,y),z),w)==op(x,op(y,op(z,w))));
law repeated(@Type T,@Fn<T,T,T> f,@Fn<T,T,T> g,T x,T y,T z,T w)
    expects(assoc(T,f),assoc(T,g))
    proves(g(g(g(x,y),z),w)==g(x,g(y,g(z,w)))) { exact grouped(g,x,y,z,w); }
law identifiers(@Type A,A size,A at) proves(size==size && at==at);
static_assert(family(1) == 2);
int main() { return family(-1); }
CPP
"$cppl" -std=c++20 properties.cpp --cppl-emit-evidence=properties.ev -o properties
./properties
"$recheck" properties.ev | grep -F '3 proven assumption-free'
grep -Fq '(focus 0 (direct 0' properties.ev
cat > combined-properties.cpp <<'CPP'
law properties(@Type T,@Fn<T,T,T> op,T x,T y,T z,T w)
    expects(forall(T a,T b,T c){op(op(a,b),c)==op(a,op(b,c)) && op(a,op(b,c))==op(op(a,b),c)})
    proves(op(op(op(x,y),z),w)==op(x,op(y,op(z,w))));
law bilateral(@Type T,@Fn<T,T,T> op,T e,T x,T y,T z)
    expects(forall(T a,T b,T c){op(op(a,b),c)==op(a,op(b,c))},
            forall(T a){op(e,a)==a && op(a,e)==a}, op(y,x)==e,op(x,z)==e)
    proves(y==z);
law several(@Type A,@Fn<A,A,@Prop> r,A x,A y,A z,A w,A k,A l)
    expects(forall(A a,A b,A c){r(a,b)&&r(b,c)==>r(a,c)},r(x,y),r(y,z),r(z,w),r(w,k),r(k,l))
    proves(r(x,l) && r(z,l));
law mapped(@Type T,@Fn<T,T,T> op,@Fn<T,@Prop> P,T x,T y,T z,T w)
    expects(forall(T a,T b,T c){op(op(a,b),c)==op(a,op(b,c))}, P(op(op(op(x,y),z),w)))
    proves(P(op(x,op(y,op(z,w)))));
law apply(@Type T,@Fn<T,T,T> op,T x,T y,T z)
    expects(forall(T a,T b,T c){op(op(a,b),c)==op(a,op(b,c))}) proves(op(op(x,y),z)==op(x,op(y,z)));
law concrete(@Z x,@Z y,@Z z) proves((x*y)*z==x*(y*z)) { exact apply(@Z,lambda(@Z a,@Z b){a*b},x,y,z); }
law guide(@Type T,@Fn<T,T,T> op,T x,T y,T z,T w)
    expects(forall(T a,T b,T c){op(op(a,b),c)==op(a,op(b,c))})
    proves(op(op(op(x,y),z),w)==op(x,op(y,op(z,w))));
law pass(@Type T,@Fn<T,T,T> op,T x,T y,T z,T w)
    expects(forall(T a,T b,T c){op(a,op(b,c))==op(op(a,b),c)})
    proves(op(op(op(x,y),z),w)==op(x,op(y,op(z,w)))) { exact guide(op,x,y,z,w); }
law curried(@Type T,@Fn<T,T,@Prop> r,T x,T y,T z,T w)
    expects(forall(T a,T b,T c){r(a,b)==>r(b,c)==>r(a,c)},r(x,y),r(y,z),r(z,w))
    proves(r(x,w));
law meet(@Type T,@Fn<T,T,T> op,T x,T y,T z,T w)
    expects(forall(T a,T b,T c){op(op(a,b),c)==op(a,op(b,c))},
            forall(T a,T b){op(a,b)==op(b,a)},forall(T a){op(a,a)==a})
    proves(op(op(op(x,y),z),op(x,w))==op(x,op(y,op(z,w))));
law monotonic(@Type A,@Type B,@Fn<A,A,@Prop> r,@Fn<B,B,@Prop> s,@Fn<A,B> f,A x,A y,A z,A w,A q,A p)
expects(forall(A a,A b,A c){r(a,b)&&r(b,c)==>r(a,c)},forall(A a,A b){r(a,b)==>s(f(a),f(b))},r(x,y),r(y,z),r(z,w),r(w,q),r(q,p))
proves(s(f(x),f(p)) && s(f(x),f(q)));
CPP
"$cppl" -std=c++20 -fsyntax-only combined-properties.cpp --cppl-emit-evidence=combined-properties.ev
"$recheck" combined-properties.ev | grep -F '11 proven assumption-free'
grep -Fq '(leaf 1 (instance 0 ' combined-properties.ev
for edit in 's/(leaf 1 /(leaf 0 /' 's/(leaf 0)/(leaf 0 (instance 0 (ref 99)))/'; do
    sed "$edit" combined-properties.ev > bad-scopes.ev
    reject_artifact combined-properties.ev bad-scopes.ev bad-scopes.log
done
refuse kernel-rejection <<'CPP'
law wrong(@Type T,@Fn<T,T,@Prop> r,T x,T y,T z,T w)
    expects(forall(T a,T b,T c){r(a,b)&&r(b,c)==>r(a,c)},r(x,y),r(y,z),r(z,w))
    proves(r(x,w) && r(w,x));
CPP
refuse kernel-rejection <<'CPP'
law wrong(@Type T,@Fn<T,T,T> op,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T x,T y,T z,T w)
    expects(forall(T a,T b,T c){op(op(a,b),c)==op(a,op(b,c))}, P(op(op(op(x,y),z),w)))
    proves(Q(op(x,op(y,op(z,w)))));
CPP
refuse kernel-rejection <<'CPP'
@def assoc(@Type T,@Fn<T,T,T> op) : @Prop =
    forall(T a,T b,T c){op(op(a,b),c)==op(a,op(b,c))};
law mismatched(@Type T,@Fn<T,T,T> f,@Fn<T,T,T> g,T x,T y,T z,T w)
    expects(assoc(T,f))
    proves(g(g(g(x,y),z),w)==g(x,g(y,g(z,w))));
CPP

# An operation is neither associative nor commutative by its type.
refuse 'typed Law is not proven' <<'CPP'
law missing(@Type T,@Fn<T,T,T> op,T x,T y,T z,T w)
    expects(forall(T a,T b){op(a,b)==op(b,a)})
    proves(op(op(op(x,y),z),w)==op(x,op(y,op(z,w))));
CPP
refuse 'typed Law is not proven' <<'CPP'
law gap(@Type T,@Fn<T,T,@Prop> r,T a,T b,T c,T d,T e,T f)
    expects(forall(T x,T y,T z){r(x,y) && r(y,z) ==> r(x,z)},r(a,b),r(b,c),r(d,e),r(e,f))
    proves(r(a,f));
CPP
refuse 'typed Law is not proven' <<'CPP'
law conditional(@Type T,@Fn<T,T,T> op,@Fn<T,@Prop> p,T x,T y,T z,T w)
    expects(forall(T a,T b,T c){p(c) ==> op(op(a,b),c)==op(a,op(b,c))},p(w))
    proves(op(op(op(x,y),z),w)==op(x,op(y,op(z,w))));
CPP
refuse 'typed Law is not proven' <<'CPP'
law commute(@Type A,@Fn<A,A,A> op,A x,A y)
    expects(forall(A a,A b){op(a,b)==op(b,a)}) proves(op(x,y)==op(y,x));
law missing(@Type A,@Fn<A,A,A> op,@Fn<A,A,A> other,A x,A y)
    expects(forall(A a,A b){other(a,b)==other(b,a)}) proves(op(x,y)==op(y,x)) { exact commute(op,x,y); }
CPP
# A true conclusion does not discharge an invalid universal prerequisite.
refuse 'kernel-rejection' <<'CPP'
law needs(@Type T,@Fn<T,T,T> op,T x)
    expects(forall(T a,T b){op(a,b)==op(b,a)}) proves(x==x);
law bad(@N x) proves(x==x) { exact needs(@N,lambda(@N a,@N b){a+@N(0)},x); }
CPP

# SCHEMA-023, SCHEMA-063, INDUCT-001. No model or field name implies an equation.
cat > products.cpp <<'CPP'
@structure Operations(@Level u,@Type<u> T) {
    @Fn<T,T,T> combine;
    T neutral;
    @Fn<@N,T,T> repeat;
}
law unique(@Level u,@Type<u> A,@Instance<Operations<u,A>> d,A x,A y,A z)
    expects(forall(A a,A b,A c){d.combine(d.combine(a,b),c)==d.combine(a,d.combine(b,c))},
            forall(A a){d.combine(d.neutral,a)==a},
            forall(A a){d.combine(a,d.neutral)==a},
            forall(A a,A b){d.combine(a,b)==d.combine(b,a)},
            d.combine(x,y)==d.neutral,d.combine(x,z)==d.neutral)
    proves(y==z);
law distribute(@Level u,@Type<u> A,@Instance<Operations<u,A>> d,A x,A y,@N n)
    expects(forall(A a,A b,A c){d.combine(d.combine(a,b),c)==d.combine(a,d.combine(b,c))},
            forall(A a){d.combine(d.neutral,a)==a},
            forall(A a){d.combine(a,d.neutral)==a},
            forall(A a,A b){d.combine(a,b)==d.combine(b,a)},
            forall(A a){d.repeat(@N(0),a)==d.neutral},
            forall(@N i,A a){d.repeat(i+@N(1),a)==d.combine(d.repeat(i,a),a)})
    proves(d.repeat(n,d.combine(x,y))==d.combine(d.repeat(n,x),d.repeat(n,y)));
CPP
"$cppl" -std=c++20 -c products.cpp -o products.o --cppl-emit-interface=products.cppli
cp products.cpp product-use.cpp
cat >> product-use.cpp <<'CPP'
law productUse(@Level u,@Type<u> A,@Instance<Operations<u,A>> d,A x,A y,@N n)
    expects(forall(A a,A b,A c){d.combine(d.combine(a,b),c)==d.combine(a,d.combine(b,c))},
            forall(A a){d.combine(d.neutral,a)==a},
            forall(A a){d.combine(a,d.neutral)==a},
            forall(A a,A b){d.combine(a,b)==d.combine(b,a)},
            forall(A a){d.repeat(@N(0),a)==d.neutral},
            forall(@N i,A a){d.repeat(i+@N(1),a)==d.combine(d.repeat(i,a),a)})
    proves(d.repeat(n,d.combine(x,y))==d.combine(d.repeat(n,x),d.repeat(n,y))) { exact distribute(u,A,d,x,y,n); }
CPP
"$cppl" -std=c++20 -fsyntax-only product-use.cpp --cppl-import-interface=products.cppli \
    --cppl-emit-evidence=product-use.ev --cppl-emit-projection=product-use.ii
"$recheck" product-use.ev > product-use.log
grep -Fq '3 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 3 obligations' product-use.log
test "$(grep -c 'typed Law imported from .*products.cppli' product-use.ev)" = 2
grep -Fq '(balance 0 (insert 5) (insert 4))' product-use.ev
grep -Fq '(iterate 2)' product-use.ev
grep -Fq '(forall_elim 1 ' product-use.ev
if grep -Eq 'Operations|productUse|@Instance' product-use.ii; then exit 1; fi
sed '6s/(insert 5)/(insert 4)/' product-use.ev > wrong-unit.ev
reject_artifact product-use.ev wrong-unit.ev wrong-unit.log
sed '7s/(iterate 2)/(iterate 0)/' product-use.ev > wrong-iteration.ev
reject_artifact product-use.ev wrong-iteration.ev wrong-iteration.log
# Each of these units is refused: products.cpp without commutativity, with
# the inverse of another element, with one operand twice in the conclusion,
# with a step of two, and with a base that is not the neutral element.
varied products.cpp products_without_commutativity \
    '<             forall(A a,A b){d.combine(a,b)==d.combine(b,a)},' \
    '<             forall(A a,A b){d.combine(a,b)==d.combine(b,a)},'
refuse 'not proven' < "$fixtures/products_without_commutativity.cpp"
varied products.cpp products_inverse_of_another \
    '<             d.combine(x,y)==d.neutral,d.combine(x,z)==d.neutral)' \
    '>             d.combine(x,y)==d.neutral,d.combine(y,z)==d.neutral)'
refuse 'not proven' < "$fixtures/products_inverse_of_another.cpp"
varied products.cpp products_repeated_operand \
    '<     proves(d.repeat(n,d.combine(x,y))==d.combine(d.repeat(n,x),d.repeat(n,y)));' \
    '>     proves(d.repeat(n,d.combine(x,y))==d.combine(d.repeat(n,x),d.repeat(n,x)));'
refuse 'kernel-rejection' < "$fixtures/products_repeated_operand.cpp"
varied products.cpp products_step_of_two \
    '<             forall(@N i,A a){d.repeat(i+@N(1),a)==d.combine(d.repeat(i,a),a)})' \
    '>             forall(@N i,A a){d.repeat(i+@N(2),a)==d.combine(d.repeat(i,a),a)})'
refuse 'kernel-rejection' < "$fixtures/products_step_of_two.cpp"
varied products.cpp products_base_not_neutral \
    '<             forall(A a){d.repeat(@N(0),a)==d.neutral},' \
    '>             forall(A a){d.repeat(@N(0),a)==a},'
refuse 'kernel-rejection' < "$fixtures/products_base_not_neutral.cpp"

# RFC 0051. Declaration-local slots and all actual indices survive import.
cat > telescope.cpp <<'CPP'
@structure ProductOp(@Level u,@Type<u> A) { @Fn<A,A,A> mul; }
@structure Action(@Level u,@Type<u> A,@Type<u> B,@Instance<ProductOp<u,A>> d) { @Fn<A,B,B> act; }
law pointwise(@Level u,@Type<u> A,@Type<u> B,@Instance<ProductOp<u,A>> d,
              @Instance<Action<u,A,B,d>> s,A x,A y,B z)
    expects(x==y) proves(s.act(x,z)==s.act(y,z));
law specialized(@Type<1> A,@Type<1> B,@Instance<ProductOp<1,A>> d,@Instance<Action<1,A,B,d>> s,A a,A b,B k)
    expects(a==b) proves(s.act(a,k)==s.act(b,k)) { exact pointwise(1,A,B,d,s,a,b,k); }
law indexed(@Family(@Level v,@Type<v> T,@N k){@Type<v>} V,
            @Level u,@Type<u> A,@N n,@Fn<V(u,A,n),@Prop> p,V(u,A,n) x) expects(p(x)) proves(p(x));
law concrete(@Level u,@Type<u> A,@N n,@Fn<@Sized<A,n>,@Prop> p,@Sized<A,n> x)
    expects(p(x)) proves(p(x)) { exact indexed(family(@Level w,@Type<w> T,@N k){@Sized<T,k>},u,A,n,p,x); }
law ordered(@Family(@Level v,@Type<v> T,@N k){@Type<v>} F,@Level u,@Type<u> A,@N n,
    @Fn<F(u,A,n),@Prop> p,F(u,A,n) x) expects(p(x)) proves(p(x))
    { exact indexed(F,u,A,n,p,x); }
law boundedFamily(@Family(@N n,@Fin<n> i){@Type} F,@N n,@Fin<n> i,F(n,i) x) proves(x==x);
law instanceFamily(@Family(@Level s,@Type<s> T,@Instance<ProductOp<s,T>> op){@Type<s>} F,
    @Level u,@Type<u> A,@Instance<ProductOp<u,A>> m,F(u,A,m) x) proves(x==x);
law projection(@Level u,@Type<u> T,@Instance<ProductOp<u,T>> m,T x,T y)
    expects(x==y) proves(m.mul(x,x)==m.mul(x,y));
law projected(@Type<1> T,T x,T y) expects(x==y) proves(x==x)
    { exact projection(1,T,ProductOp(lambda(T a,T b){a}),x,y); }
CPP
"$cppl" -std=c++20 -c telescope.cpp -o telescope.o --cppl-emit-interface=telescope.cppli
cp telescope.cpp scope.cpp
cat >> scope.cpp <<'CPP'
law transfer(@Level u,@Type<u> T,@Instance<ProductOp<u,T>> d,T a,T b)
    expects(a==b) proves(d.mul(a,a)==d.mul(a,b)) { exact projection(u,T,d,a,b); }
CPP
"$cppl" -std=c++20 -fsyntax-only scope.cpp --cppl-import-interface=telescope.cppli \
    --cppl-emit-evidence=scope.ev --cppl-emit-projection=scope.ii
"$recheck" scope.ev > scope.log
grep -Fq '10 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 10 obligations' scope.log
test "$(grep -c 'typed Law imported from .*telescope.cppli' scope.ev)" = 9
test "$(grep -c '(forall_elim ' scope.ev)" = 5
if grep -Eq 'pointwise|transfer|ProductOp|@Family' scope.ii; then exit 1; fi
sed '6s/(actuals 0 (ref 0)/(actuals 0 (ref 1)/' scope.ev > swapped-level.ev
reject_artifact scope.ev swapped-level.ev swapped-level.log
sed '8s/(fiber 0 (ref 1) (rigid 2) (ref 3))/(fiber 0 (ref 1) (rigid 2))/' scope.ev > short-family.ev
reject_artifact scope.ev short-family.ev short-family.log
refuse 'ordered type argument universe mismatch' <<'CPP'
@structure S(@Level u,@Type<u> A) { A v; }
law bad(@Type<1> A,@Instance<S<0,A>> m) proves(m.v==m.v);
CPP
refuse 'structure application arity' <<'CPP'
@structure S(@Level u,@Type<u> A) { A v; }
law bad(@Type A,@Instance<S<A>> m) proves(true);
CPP
refuse 'different ordered structure arguments' <<'CPP'
@structure S(@Level u,@Type<u> T) { T item; }
@structure D(@Level u,@Type<u> T,@Instance<S<u,T>> i) { T more; }
law base(@Type T,@Instance<S<0,T>> i,@Instance<D<0,T,i>> x) proves(x.more==x.more);
law wrong(@Type T,@Instance<S<0,T>> i,@Instance<S<0,T>> j,@Instance<D<0,T,i>> x)
    proves(x.more==x.more) { exact base(T,j,x); }
CPP
refuse 'different ordered instance parameter' <<'CPP'
@structure S(@Level u,@Type<u> T) { T item; }
@structure D(@Level u,@Type<u> T,@Instance<S<u,T>> i) { T more; }
law bad(@Type A,@Type B,@Instance<S<0,A>> s,@Instance<D<0,B,s>> d) proves(true);
CPP
refuse 'family application arity' <<'CPP'
law bad(@Family(@Type T,@N n){@Type} F,@Type T,F(T) x) proves(true);
CPP
refuse 'ordered value argument type mismatch' <<'CPP'
law bad(@Family(@N k,@Fin<k> i){@Type} F,@N n,@N m,@Fin<m> j,F(n,j) x) proves(true);
CPP
refuse 'family result universe mismatch' <<'CPP'
law base(@Family(@Level u,@Type<u> T){@Type} F) proves(true);
law wrong(@Type T) proves(true) { exact base(family(@Level v,@Type<v> A){A}); }
CPP
refuse 'different types' <<'CPP'
law wrong(@Family(@Type T,@N k){@Type} F,@Type A,@N i,@N j,F(A,i) x,F(A,j) y) proves(x==y);
CPP
refuse 'unknown typed Law binder' <<'CPP'
law bad(@Level u,@Type<u> T,@Family(@Type<u> A,@N i){@Type} F) proves(true);
CPP

# SCHEMA-028. Reflected equality is local to the supplied decision.
cat > decisions.cpp <<'CPP'
law yes(@Type T,@Fn<T,T,bool> d,T x,T y)
    expects(forall(T a,T b){holds(d(a,b)) <==> (a==b)},x==y)
    proves(((x==y)?@N(5):@N(2))==@N(5));
law no(@Type T,@Fn<T,T,bool> d,T x,T y)
    expects(forall(T a,T b){holds(d(a,b)) <==> (a==b)},x!=y)
    proves(((x==y)?@N(5):@N(2))==@N(2));
law alternative(@Type T,@Fn<T,T,bool> d,T x,T y)
    expects(forall(T a,T b){holds(d(a,b)) <==> (a==b)})
    proves((x==y)||!(x==y));
law whenTrue(@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d,T x)
    expects(forall(T a){holds(d(a)) <==> p(a)},p(x))
    proves((holds(d(x)) ? @N(3):@N(1))==@N(3));
law whenFalse(@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d,T x)
    expects(forall(T a){holds(d(a)) <==> p(a)},!p(x))
    proves((holds(d(x)) ? @N(3):@N(1))==@N(1));
law reversedDecision(@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d,T x)
    expects(holds(d(x)) <==> p(x)) proves(!p(x) || p(x));
law rightArm(@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d,T x)
    expects(holds(d(x)) <==> p(x),!p(x)) proves(@N(1)==(holds(d(x)) ? @N(3):@N(1)));
law choiceIff(@Type T,bool b,T x,T y,T z)
    proves(((holds(b) ? x:y)==z) <==> ((holds(b) ? x:y)==z));
CPP
"$cppl" -std=c++20 -c decisions.cpp -o decisions.o --cppl-emit-interface=decisions.cppli
cp decisions.cpp decide-use.cpp
cat >> decide-use.cpp <<'CPP'
law useYes(@Type A,@Fn<A,A,bool> e,A a,A b)
    expects(forall(A x,A y){holds(e(x,y)) <==> (x==y)},a==b)
    proves(((a==b)?@N(5):@N(2))==@N(5)) { exact yes(A,e,a,b); }
CPP
"$cppl" -std=c++20 -fsyntax-only decide-use.cpp --cppl-import-interface=decisions.cppli \
    --cppl-emit-evidence=decisions.ev --cppl-emit-projection=decisions.ii
"$recheck" decisions.ev > decisions.log
grep -Fq '9 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 9 obligations' decisions.log
test "$(grep -c 'typed Law imported from .*decisions.cppli' decisions.ev)" = 8
test "$(grep -c 'schema1 (law 1 ' decisions.ev)" = 8
sed -n '13p' decisions.ev | { grep -Fq 'schema1 (law 0 ' && cat > /dev/null; }
grep -Fq '(forall_elim 0 ' decisions.ev
if grep -Eq 'useYes|whenFalse|@Fn' decisions.ii; then exit 1; fi
sed '6s/(iff 0 /(imp 0 /' decisions.ev > partial-decision.ev
reject_artifact decisions.ev partial-decision.ev partial-decision.log
sed '6s/(law 1 /(law 0 /' decisions.ev > changed-decision.ev
reject_artifact decisions.ev changed-decision.ev changed-decision.log
refuse 'kernel-rejection' <<'CPP'
law wrongDecision(@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d,@Fn<T,bool> e,T x)
    expects(holds(d(x)) <==> p(x),p(x)) proves((holds(e(x)) ? @N(3):@N(1))==@N(3));
CPP
refuse 'kernel-rejection' <<'CPP'
law wrongAlternative(@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d,T x,T y)
    expects(holds(d(x)) <==> p(x)) proves(p(y)||!p(y));
CPP
refuse 'kernel-rejection' <<'CPP'
law otherNegation(@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d,T x,T y)
    expects(holds(d(x)) <==> p(x)) proves(p(x)||!p(y));
CPP
refuse 'kernel-rejection' <<'CPP'
law missingDirection(@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d,T x)
    expects(holds(d(x)) ==> p(x)) proves(p(x)||!p(x));
CPP
refuse 'kernel-rejection' <<'CPP'
law unrelatedDecision(@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d,T x,T y)
    expects(holds(d(y)) <==> p(y),holds(d(x)) ==> p(x)) proves(p(x)||!p(x));
CPP
refuse 'kernel-rejection' <<'CPP'
law opaque(@Prop P,@Prop Q) expects(P <==> Q) proves(P||!P);
CPP
refuse 'kernel-rejection' <<'CPP'
law falseArm(@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d,T x)
    expects(holds(d(x)) <==> p(x),!p(x)) proves((holds(d(x)) ? @N(3):@N(1))==@N(3));
CPP
refuse 'kernel-rejection' <<'CPP'
law trueArm(@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d,T x)
    expects(holds(d(x)) <==> p(x),p(x)) proves((holds(d(x)) ? @N(3):@N(1))==@N(1));
CPP

# RFC 0053. Keep the actual sort, index and decision through replay.
cat > collection-source.cpp <<'CPP'
law dimension(@Level u,@N n,@Type<u> T,@Sized<T,(n)> v) proves(size(v)==n);
law readElement(@Level u,@Type<u> T,@Seq<T> s,T x,@N i)
    expects(h:i<size(s),at(s,i,h)==x) proves(x==at(s,i,h));
law castEqual(@Level u,@N n,@N m,@Type<u> T) expects(h:n==m)
    proves(forall(@Sized<T,n> v,@Sized<T,n> w){v==w ==> (transport(v,m,h)==transport(w,m,h))});
law reflected(@Level u,@Type<u> T,@Fn<T,T,bool> d,T x,T y)
    expects(forall(T a,T b){holds(d(a,b)) <==> (a==b)})
    proves(decide(x==y)==d(x,y));
law reflectedBranch(@Type T,@Fn<T,T,bool> d,T x,T y)
    expects(forall(T a,T b){holds(d(a,b)) <==> (a==b)})
    proves(((x==y)?@N(2):@N(1))==(holds(d(x,y))?@N(2):@N(1)));
law getCount(@Level u,@Type<u> T,@Fn<T,T,bool> d,@Map<T,@N> m,T x,@N n)
    expects(forall(T a,T b){holds(d(a,b)) <==> (a==b)},h:contains(m,x),at(m,x,h)==n)
    proves(n==at(m,x,h));
law sameResult(@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d)
    expects(forall(T a){holds(d(a)) <==> p(a)})
    proves(forall(T x){(holds(d(x)) ? @N(0) : @N(0))==@N(0)});
law singleton(@Type T,T x,T y,@N n) expects(@N(0)<((x==y)?n:@N(0))) proves(y==x);
law countMono(@Type T,T x,@N n,@N m) expects(n<=m)
    proves(forall(T y){((x==y)?n:@N(0))<=((x==y)?m:@N(0))});
law notEmpty(@Type T,T x) proves(!forall(T y){((x==y)?@N(1):@N(0))==@N(0)});
law countSym(@Type T,T x,T y)
    proves((@N(0)+((x==y)?@N(1):@N(0)))==((y==x)?@N(1):@N(0)));
law member(@Type T,@N n,@Sized<T,n> s) expects(@N(0)<n)
    proves(exists(T x){exists(@N i){i<size(s) && branch(i<size(s),h,at(s,i,h),x)==x}});
law emptyList(@Type T,@N n,@Sized<T,n> s)
    proves(n==@N(0) <==> forall(T x){!exists(@N i){i<size(s) && branch(i<size(s),h,at(s,i,h),x)==x}});
law excluded(@Type T,@Seq<T> s,T y)
    proves((forall(T x){(exists(@N i){i<size(s) && branch(i<size(s),h,at(s,i,h),x)==x}) ==> !(x==y)})
        <==> !exists(@N i){i<size(s) && branch(i<size(s),h,at(s,i,h),y)==y});
law image(@Type A,@Type B,@Fn<A,B> f,@Fn<B,@Prop> p,@Seq<A> s)
    proves((forall(B y){(exists(@N i){i<size(s) && branch(i<size(s),h,f(at(s,i,h)),y)==y}) ==> p(y)})
       <==> forall(A x){(exists(@N j){j<size(s) && branch(j<size(s),g,at(s,j,g),x)==x}) ==> p(f(x))});
CPP
"$cppl" -std=c++20 -c collection-source.cpp -o collection-source.o --cppl-emit-interface=collection-source.cppli
cp collection-source.cpp collections.cpp
cat >> collections.cpp <<'CPP'
law dimensionUse(@Level u,@N i,@Type<u> A,@Sized<A,i> xs) proves(size(xs)==i)
    { exact dimension(u,i,A,xs); }
law useCount(@Level v,@Type<v> A,@Fn<A,A,bool> e,@Map<A,@N> k,A y,@N i)
    expects(forall(A a,A b){holds(e(a,b)) <==> (a==b)},w:contains(k,y),at(k,y,w)==i)
    proves(i==at(k,y,w)) { exact getCount(v,A,e,k,y,i); }
CPP
"$cppl" -std=c++20 -fsyntax-only collections.cpp --cppl-import-interface=collection-source.cppli \
    --cppl-emit-evidence=collections.ev --cppl-emit-projection=collections.ii
"$recheck" collections.ev > collections.log
grep -Fq '17 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 17 obligations' collections.log
test "$(grep -c 'typed Law imported from .*collection-source.cppli' collections.ev)" = 15
grep -Fq '(forall_elim 5 ' collections.ev
if grep -Eq 'dimensionUse|useCount|sameResult|@Sized|@Map' collections.ii; then exit 1; fi
sed 's/(forall_elim 5 /(forall_elim 4 /' collections.ev > wrong-reflection.ev
reject_artifact collections.ev wrong-reflection.ev wrong-reflection.log
# Each of these units is refused: collections.cpp with `getCount` applied to a
# decision of which nothing is assumed, and without the premise that states
# the value at the key.
varied collections.cpp collections_other_decision \
    '< law useCount(@Level v,@Type<v> A,@Fn<A,A,bool> e,@Map<A,@N> k,A y,@N i)' \
    '> law useCount(@Level v,@Type<v> A,@Fn<A,A,bool> e,@Fn<A,A,bool> f,@Map<A,@N> k,A y,@N i)' \
    '<     proves(i==at(k,y,w)) { exact getCount(v,A,e,k,y,i); }' \
    '>     proves(i==at(k,y,w)) { exact getCount(v,A,f,k,y,i); }'
refuse 'kernel-rejection' < "$fixtures/collections_other_decision.cpp"
varied collections.cpp collections_without_value \
    '<     expects(forall(A a,A b){holds(e(a,b)) <==> (a==b)},w:contains(k,y),at(k,y,w)==i)' \
    '>     expects(forall(A a,A b){holds(e(a,b)) <==> (a==b)},w:contains(k,y))'
refuse 'kernel-rejection' < "$fixtures/collections_without_value.cpp"
sed '6s/(sized 0 (rigid 2)/(sized 0 (rigid 1)/' collections.ev > bad-sort.ev
reject_artifact collections.ev bad-sort.ev bad-sort.log
sed '9s/(iff 0 /(imp 0 /' collections.ev > bad-reflection.ev
reject_artifact collections.ev bad-reflection.ev bad-reflection.log
refuse 'kernel-rejection' <<'CPP'
law filterBad(@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d) expects(forall(T a){holds(d(a)) <==> p(a)})
    proves(forall(T x){(holds(d(x)) ? @N(0) : @N(1))==@N(0)});
CPP
refuse 'kernel-rejection' <<'CPP'
law wrongCount(@Type T,T x,T y) proves(@N(0)<((x==y)?@N(1):@N(0)));
CPP
refuse 'kernel-rejection' <<'CPP'
law switched(@Type T,T a,T b,@N n,@N m) expects(n<=m)
    proves(((a==b)?m:@N(0))<=((a==b)?n:@N(0)));
CPP
refuse 'unsupported decision' <<'CPP'
law noDecision(@Type T,@Fn<T,T,bool> d,T x,T y) expects(forall(T a,T b){holds(d(a,b)) ==> (a==b)})
    proves(decide(x==y)==d(x,y));
CPP
refuse 'expected a decidable guard' <<'CPP'
law noBranch(@Type T,T x,T y) proves(((x==y)?@N(1):@N(2))==@N(1));
CPP
refuse 'missing reflected key equality' <<'CPP'
law noKeyDecision(@Type T,@Fn<T,T,bool> d,@Map<T,@N> m,T x) proves(contains(m,x)==>contains(m,x));
CPP
refuse 'missing or mismatched membership proof' <<'CPP'
law staleKey(@Type T,@Fn<T,T,bool> d,@Map<T,@N> m,T x,T y)
    expects(forall(T a,T b){holds(d(a,b)) <==> (a==b)},h:contains(m,x))
    proves(at(m,y,h)==at(m,y,h));
CPP
refuse 'mismatched transport proof' <<'CPP'
law reversed(@Type T,@N n,@N m,@Sized<T,n> s) expects(h:m==n) proves(size(transport(s,m,h))==m);
CPP
refuse 'expected level-zero value' <<'CPP'
law lifted(@Type<1> T,@Seq<T> s) proves(size(down(up(s,0,1),0,1))==size(s));
CPP
refuse 'kernel-rejection' <<'CPP'
law wrongImage(@Type A,@Type B,@Fn<A,B> f,@Fn<A,B> g,@Fn<B,@Prop> p,@Seq<A> s)
    proves((forall(B y){(exists(@N i){i<size(s) && branch(i<size(s),h,f(at(s,i,h)),y)==y}) ==> p(y)})
       <==> forall(A x){(exists(@N j){j<size(s) && branch(j<size(s),b,at(s,j,b),x)==x}) ==> p(g(x))});
CPP

# RFC 0052. Every ordinary position retains the bound after substitution.
cat > fibers.cpp <<'CPP'
@structure IndexOps(@Type T) { T start; @Fn<T,T> next; }
@inductive IndexFlag { YesIndex; NoIndex; }
@def stay(@N n,@Fin<n> x) : @Fin<n> = x;
law finiteCall(@N n,@Fn<@Fin<n>,@Fin<n>> f,@Fin<n> x) proves(value(f(x))<n);
law finitePi(@Pi(@N n,@Fin<n> i){@Fin<n>} f,@N m,@Fin<m> j) proves(value(f(m,j))<m);
law finiteBeta(@N n,@Fin<n> x) proves(value(x)<n)
    { exact finitePi(lambda(@N k,@Fin<k> i){i},n,x); }
law finitePair(@N n,@Sigma(@Fin<n> i){@Fin<value(i)>} p)
    proves(value(fst(p))<n && value(snd(p))<value(fst(p)));
law finiteChoice(@N n,@Fin<n> x,@Fin<n> y)
    proves(value(branch(value(x)<value(y),h,x,y))<n);
law finiteMatch(@N n,@Fin<n> x,@Fin<n> y)
    proves(value(match(YesIndex){YesIndex=>x,NoIndex=>y})<n);
law finiteField(@Instance<IndexOps<@Fin<@N(3)>>> d)
    proves(value(d.next(d.start))<@N(3));
law finiteDef(@N n,@Fin<n> x) proves(value(stay(n,x))<n);
law finiteFamily(@Family<@N> F,@Pi(@N k,F(k) a){@Prop} p,@N n,F(n) x) expects(p(n,x)) proves(p(n,x));
law finiteInstance(@N n,@Fin<n> x) expects(value(x)<n) proves(value(x)<n)
    { exact finiteFamily(family(@N j){@Fin<j>},lambda(@N k,@Fin<k> i){value(i)<k},n,x); }
law finiteNested(@N n) proves(forall(@Fin<n> i){exists(@Fin<n> j){value(i)==value(j)}});
law finiteFromPremise(@N n) expects(exists(@Fin<n> i){true}) proves(@N(0)<n);
law finiteSuccessor(@N n) proves(exists(@Fin<n+@N(1)> i){value(i)==n});
law finiteUnderAll(@N n) proves(forall(@N k){exists(@Fin<k+@N(1)> j){value(j)==k}});
law finiteFunctionWitness(@N n,@Fn<@N,@Fin<n>> f,@Fn<@Fin<n>,@Prop> p)
    expects(p(f(n))) proves(exists(@Fin<n> i){p(i)});
law finiteTwo(@N n,@Fin<n> x) proves(value(x)+@N(1)<=n);
law finiteScalar(@Pi(@N n,@Fin<n> i){@Fin<n>} f,@N n,@Fin<n> i)
    proves(value(f(n,i))+@N(1)<=n);
law finiteCompound(@N n,@Fn<@Fin<n+@N(1)>,@Prop> p,@Fin<n+@N(1)> x)
    expects(p(x)) proves(exists(@Fin<n+@N(1)> j){p(j)});
law finiteUnpack(@N n,@Fn<@Fin<n>,@Prop> p)
    expects(exists(@Fin<n> i){p(i)}) proves(exists(@Fin<n> j){p(j)});
law finiteAll(@N n) proves(forall(@Fin<n> i){value(i)<n});
law finiteLocal(@N outer) proves(forall(@N k){exists(@Fin<@N(2)> j){value(j)==@N(1)}});
CPP
"$cppl" -std=c++20 -fsyntax-only fibers.cpp --cppl-emit-evidence=fibers.ev --cppl-emit-projection=fibers.ii
"$recheck" fibers.ev > fibers.log
grep -Fq '21 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 21 obligations' fibers.log
test "$(grep -c '^PROVEN obligation typed:' fibers.log)" = 21
test "$(grep -c '(forall_elim ' fibers.ev)" = 2
if grep -Eq 'finitePi|finiteBeta|IndexOps|IndexFlag|@Fin' fibers.ii; then exit 1; fi
sed '7s/(local 0)/(local 1)/' fibers.ev > wrong-fiber.ev
reject_artifact fibers.ev wrong-fiber.ev wrong-fiber.log
sed '9s/(local 0)/(local 1)/' fibers.ev > wrong-sigma.ev
reject_artifact fibers.ev wrong-sigma.ev wrong-sigma.log
refuse 'dependent call domain mismatch' <<'CPP'
law swapped(@Pi(@N n,@N m,@Fin<n> i){@Prop} p,@N n,@N m,@Fin<m> j)
    expects(n==m) proves(p(n,m,j));
CPP
refuse 'different choice arm types' <<'CPP'
law wrongChoice(@N n,@N m,@Fin<n> x,@Fin<m> y)
    proves(value(branch(true,h,x,y))<n);
CPP
refuse 'expected natural finite bound' <<'CPP'
law wrongResult(@Pi(@N n){@Fin<@Z(2)>} f) proves(true);
CPP
refuse 'kernel-rejection' <<'CPP'
law smaller(@N n,@N m,@Fn<@Fin<n>,@Fin<n>> f,@Fin<n> i) proves(value(f(i))<m);
CPP
refuse 'kernel-rejection' <<'CPP'
law zeroIsEmpty(@N n) expects(n==@N(0)) proves(exists(@Fin<n> i){true});
CPP
refuse 'kernel-rejection' <<'CPP'
law escape(@N n) expects(exists(@Fin<n> i){value(i)==@N(0)}) proves(n==@N(1));
CPP

# SCHEMA-022. Keep the two saturated argument lists separate.
cat > returned.cpp <<'CPP'
@def applyOp(@Type T,@Fn<T,T> f,T x) : T = f(x);
@def testOp(@Type T,@Fn<T,@Prop> p,T x) : @Prop = p(x);
law returned(@Type T,@Fn<T,@Fn<T,T>> f,T a,T x,T y)
    expects(x==y) proves(applyOp(T,f(a),x)==applyOp(T,f(a),y));
law applied(@Type T,@Fn<T,T,T> g,T a,T x,T y)
    expects(x==y) proves(g(a,x)==g(a,y))
    { exact returned(lambda(T z){lambda(T w){g(z,w)}},a,x,y); }
law outer(@Type T,@Fn<T,@Fn<T,T>> f,T a,T b,T x)
    expects(a==b) proves(applyOp(T,f(a),x)==applyOp(T,f(b),x));
law bothLists(@Type T,@Fn<T,@Fn<T,T>> f,T a,T b,T x,T y)
    expects(a==b && x==y) proves(applyOp(T,f(a),x)==applyOp(T,f(b),y));
law captured(@Type T,@Fn<T,@Fn<T,T>> f,T a)
    proves(forall (T x){applyOp(T,f(x),a)==applyOp(T,f(x),a)});
law predicate(@Type T,@Fn<T,@Fn<T,@Prop>> f,T a,T x,T y)
    expects(testOp(T,f(a),x) && x==y) proves(testOp(T,f(a),y));
CPP
"$cppl" -std=c++20 -fsyntax-only returned.cpp --cppl-emit-evidence=returned.ev
"$recheck" returned.ev > returned.log
grep -Fq '6 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 6 obligations' returned.log
refuse 'instantiated result' <<'CPP'
@def applyOp(@Type T,@Fn<T,T> f,T x) : T = f(x);
law returned(@Type T,@Fn<T,@Fn<T,T>> f,T a,T x,T y)
    expects(x==y) proves(applyOp(T,f(a),x)==applyOp(T,f(a),y));
law swapped(@Type T,@Fn<T,T,T> g,T a,T x,T y)
    expects(x==y) proves(g(a,x)==g(a,y))
    { exact returned(lambda(T z){lambda(T w){g(w,z)}},a,x,y); }
CPP
refuse kernel-rejection <<'CPP'
@def applyOp(@Type T,@Fn<T,T> f,T x) : T = f(x);
law bad(@Type T,@Fn<T,@Fn<T,T>> f,T a,T b,T x) proves(applyOp(T,f(a),x)==applyOp(T,f(b),x));
CPP
refuse kernel-rejection <<'CPP'
@def applyOp(@Type T,@Fn<T,T> f,T x) : T = f(x);
law bad(@Type T,@Fn<T,@Fn<T,T>> f,T a,T x,T y) proves(applyOp(T,f(a),x)==applyOp(T,f(a),y));
CPP
refuse kernel-rejection <<'CPP'
@def applyOp(@Type T,@Fn<T,T> f,T x) : T = f(x);
law bad(@Type T,@Fn<T,@Fn<T,T>> f,T a,T x,T y) expects(applyOp(T,f(a),x)==applyOp(T,f(a),y)) proves(x==y);
CPP

# SCHEMA-006, SCHEMA-018, SCHEMA-022, SCHEMA-028, SCHEMA-032.
cat > definitions.cpp <<'CPP'
@def applyOp(@Type T,@Fn<T,T> f,T x) : T = f(x);
@def doubleOp(@Type A,@Fn<A,A> g) : @Fn<A,A> = lambda(A y){applyOp(A,g,g(y))};
@def first(@Type T,T x,T y) : T = true ? x : y;
@def second(@Type T,T x,T y) : T = false ? x : y;
@def isSame(@Type T,T x,T y) : @Prop = x==y;
law nestedHelper(@Type X,@Fn<X,X> h,X x)
    proves(applyOp(X,doubleOp(X,h),x)==h(h(x)));
law forwarded(@Type A,@Fn<A,A> f,A x) proves(f(f(x))==f(f(x))) { exact nestedHelper(f,x); }
law picksFirst(@Type A,A x,A y) proves(first(A,x,y)==x);
law picksSecond(@Type A,A x,A y) proves(second(A,x,y)==y);
law helperPremise(@Type T,T x,T y) expects(isSame(T,x,y)) proves(y==x);
law underBinder(@Type A,@Fn<A,A> f) proves(forall (A z){applyOp(A,f,z)==f(z)});
CPP
"$cppl" -std=c++20 -fsyntax-only definitions.cpp --cppl-emit-evidence=definitions.ev
"$recheck" definitions.ev > definitions.log
grep -Fq '6 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 6 obligations' definitions.log
test "$(grep -c '(forall_elim ' definitions.ev)" = 1
test "$(grep -c '(definitions 0' definitions.ev)" = 5
grep -Fq '(definition 0 (name_doubleOp 0)' definitions.ev
sed 's/(use 0 /(use 9 /' definitions.ev > missing-def.ev
reject_artifact definitions.ev missing-def.ev missing-def.log
grep -Fq 'missing or recursive definition' missing-def.log
refuse 'different choice arm types' <<'CPP'
@def wrong(@Type T,T x) : T = true ? x : @N(0);
law bad(@N x) proves(wrong(@N,x)==x);
CPP
refuse 'definition result type mismatch' <<'CPP'
@def wrong(@Type T,T x) : T = @N(0);
law bad(@N x) proves(wrong(@N,x)==@N(0));
CPP
refuse 'expected a decidable guard' <<'CPP'
@def wrong(@Prop p,@N n) : @N = p ? n : n;
law bad(@Prop q,@N i) proves(wrong(q,i)==i);
CPP
refuse 'incompatible parametric Law application' <<'CPP'
@def project(@Type A,A x,A y) : A = x;
law bad(@Type A,@Type B,A x,B y) proves(project(A,x,y)==x);
CPP
refuse 'forward or recursive reference' <<'CPP'
@def cycle(@N n) : @N = cycle(n);
law bad(@N n) proves(cycle(n)==n);
CPP
refuse 'typed Law is not proven' <<'CPP'
@def project(@Type A,A x,A y) : A = x;
law bad(@Type A,A x,A y) proves(project(A,x,y)==y);
CPP

# SCHEMA-007, SCHEMA-031, SCHEMA-032.
cat > inductives.cpp <<'CPP'
@inductive Color { Red; Blue; }
@inductive Count { Zero; Succ(Count); }
@def previous(Count c) : Count = match(c){Succ(p)=>p,Zero=>Zero};
law tag(Color c) proves(match(c){Blue=>Blue,Red=>Red}==c);
law chain(Count c) proves(match(c){Zero=>Zero,Succ(p)=>Succ(p)}==c);
law step(Count c) proves(previous(Succ(c))==c);
law again(Count k) proves(previous(Succ(k))==k) { exact step(k); }
law injective(Count c,Count d) expects(Succ(c)==Succ(d)) proves(c==d);
law apart(Count c) proves(Succ(c)!=Zero);
law decode(Color unused) proves(match(Blue){Blue=>@N(1),Red=>@N(0)}==@N(1));
law nested(Count c) proves(forall(Count x){previous(Succ(x))==x});
law generic(@Type T,T x) proves(x==x);
law instance(Color c) proves(c==c) { exact generic(c); }
law decideColor(Color c) proves(match(c){Blue=>Red,Red=>Blue}==match(c){Blue=>Red,Red=>Blue});
law specialized(Color c) proves(Red==Red) { exact decideColor(Blue); }
CPP
"$cppl" -std=c++20 -fsyntax-only inductives.cpp --cppl-emit-evidence=inductives.ev
"$recheck" inductives.ev > inductives.log
grep -Fq '12 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 12 obligations' inductives.log
test "$(grep -c '(forall_elim ' inductives.ev)" = 3
grep -Fq '(step 1 (name_Succ 0)' inductives.ev
sed 's/(arm 1 (name_Blue 0)/(arm 0 (name_Blue 0)/' inductives.ev > wrong-arm.ev
reject_artifact inductives.ev wrong-arm.ev wrong-arm.log
grep -Fq 'constructor does not belong to scrutinee' wrong-arm.log
refuse 'equality operands have different types' <<'CPP'
@inductive A { Red; Blue; }
@inductive B { Green; Yellow; }
law bad(A a) proves(a==Green);
CPP
refuse 'inconsistent match arm types' <<'CPP'
@inductive A { Red; Blue; }
law bad(A c) proves(match(Red){Red=>c,Blue=>@N(0)}==c);
CPP
refuse 'duplicate match arm' <<'CPP'
@inductive A { Red; Blue; }
law bad(A c) proves(match(c){Red=>Red,Red=>Red}==c);
CPP
refuse 'incomplete or excess match arms' <<'CPP'
@inductive A { Red; Blue; }
law bad(A c) proves(match(c){Red=>Red}==c);
CPP
refuse 'pattern arity mismatch' <<'CPP'
@inductive Count { Zero; Succ(Count); }
law bad(Count x) proves(match(x){Zero=>x,Succ=>x}==x);
CPP
refuse 'successor needs a field of its own type' <<'CPP'
@inductive Count { Zero; Succ(Count); }
law bad(@N x) proves(Succ(x)==Succ(x));
CPP
refuse 'typed Law is not proven' <<'CPP'
@inductive A { Red; Blue; }
law bad(A c) proves(match(c){Red=>Blue,Blue=>Red}==c);
CPP
refuse 'typed Law is not proven' <<'CPP'
@inductive Count { Zero; Succ(Count); }
law bad(Count x,Count y) proves(match(Succ(x)){Zero=>Zero,Succ(p)=>p}==y);
CPP

# SCHEMA-012, SCHEMA-036, SCHEMA-039, SCHEMA-040, SCHEMA-067.
cat > quotients.cpp <<'CPP'
@quotient Q(@Z x,@Z y) = x == y;
@lift successor(Q x) : @Z = x + @Z(1);
law congruent(Q x,Q y) expects(x==y) proves(successor(x)==successor(y));
law flipped(Q a,Q b) expects(b==a) proves(successor(b)==successor(a)) { exact congruent(b,a); }
@quotient All(@N a,@N b) = true;
@lift constant(All a) : @N = @N(0);
law unique(All a,All b) proves(constant(a)==constant(b));
@quotient Flag(bool x,bool y) = x == y;
@lift inspect(Flag f) : bool = f;
law boolean(Flag x,Flag y) expects(x==y) proves(inspect(x)==inspect(y));
CPP
"$cppl" -std=c++20 -c quotients.cpp -o quotients.o --cppl-emit-interface=quotients.cppli \
    --cppl-emit-evidence=quotients.ev
"$recheck" quotients.ev > quotients.log
grep -Fq '16 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 16 obligations' quotients.log
test "$(grep -c '^PROVEN obligation typed:scalar:' quotients.log)" = 16
grep -Fq '(specialize 4 (d' quotients.ev
grep -Fq '(project 3 (d' quotients.ev
grep -Fq '(quot 6 (d' quotients.ev
for role in QReflexive QSymmetric QTransitive successorIndependent congruent flipped; do
    grep -Fq "law proposition '$role'" quotients.log
done
cp quotients.cpp consumer-q.cpp
if grep -E '^law .*([Rr]eflexive|Symmetric|Transitive|Independent)' quotients.cppli; then exit 1; fi
"$cppl" -std=c++20 -c consumer-q.cpp -o consumer-q.o --cppl-import-interface=quotients.cppli \
    --cppl-emit-evidence=consumer-q.ev
"$recheck" consumer-q.ev > consumer-q.log
grep -Fq '16 proven assumption-free' consumer-q.log
grep -Fq 'typed Law imported from' consumer-q.ev
if sed -n '6,9p' consumer-q.ev | { grep -q 'typed Law imported from' && cat > /dev/null; }; then exit 1; fi
# With another lift the unit proves its 16 obligations, and the three that
# depend on the lift (lines 9 to 11 of the evidence) take nothing from the
# interface.
varied quotients.cpp quotients_changed_lift \
    '< @lift successor(Q x) : @Z = x + @Z(1);' \
    '> @lift successor(Q x) : @Z = x + @Z(2);'
cp "$fixtures/quotients_changed_lift.cpp" changed-q.cpp
"$cppl" -std=c++20 -fsyntax-only changed-q.cpp --cppl-import-interface=quotients.cppli \
    --cppl-emit-evidence=changed-q.ev
"$recheck" changed-q.ev > changed-q.log
grep -Fq '16 proven assumption-free' changed-q.log
if sed -n '9,11p' changed-q.ev | { grep -q 'typed Law imported from' && cat > /dev/null; }; then exit 1; fi

reject_quotient() {
    local status=0
    sed "$1" quotients.ev > broken-q.ev
    "$recheck" broken-q.ev > broken-q.log 2>&1 || status=$?
    if cmp -s quotients.ev broken-q.ev || test "$status" != 1 || grep -q '^PROVEN ' broken-q.log ||
        ! grep -Fq "$2" broken-q.log; then
        cat broken-q.log >&2
        echo "wrong quotient replay for $1" >&2
        exit 1
    fi
}
reject_quotient '6d' 'orphan quotient proof'
reject_quotient '7d' 'missing or reordered quotient proof'
reject_quotient '8d' 'missing or reordered quotient proof'
reject_quotient '9d' 'missing or cyclic scalar dependency'
reject_quotient '6h;6d;7G' 'orphan quotient proof'
reject_quotient '9s/(quot 0 /(quot 3 /' 'missing or cyclic scalar dependency'
reject_quotient '10s/(project 3 /(project 4 /' 'missing or cyclic scalar dependency'
reject_quotient '10s/(project 3 /(project 2 /' 'scalar dependency identity mismatch'
reject_quotient '11s/(specialize 4 /(specialize 5 /' 'missing or cyclic scalar dependency'
reject_quotient '7s/(ref 1)/(ref 0)/' 'different quotient relations'
reject_quotient '9s/(hyp 0)/(hyp 9)/' 'kernel rejected a typed Law proof'
refuse 'different quotient argument' <<'CPP'
@quotient A(@Z x,@Z y) = x == y;
@quotient B(@Z x,@Z y) = x == y;
@lift observe(A a) : @Z = a;
law bad(B b) proves(observe(b)==observe(b));
CPP
refuse 'lift result type mismatch' <<'CPP'
@quotient Q(@Z x,@Z y) = x == y;
@lift wrong(Q x) : @N = x;
law bad(Q a) proves(wrong(a)==wrong(a));
CPP
refuse 'kernel-rejection' <<'CPP'
@quotient Q(@Z x,@Z y) = true;
@lift expose(Q x) : @Z = x;
law bad(Q a) proves(expose(a)==expose(a));
CPP
refuse 'kernel-rejection' <<'CPP'
@quotient Q(@Z x,@Z y) = x == y;
@lift observe(Q x) : @Z = x;
law original(Q a,Q b) expects(a==b) proves(observe(a)==observe(b));
law bad(Q a,Q b) proves(observe(a)==observe(b)) { exact original(a,b); }
CPP
refuse 'scalar application result mismatch' <<'CPP'
@quotient Q(@Z x,@Z y) = x == y;
law original(Q a,Q b) expects(a==b) proves(a==b);
law bad(Q a,Q b) expects(a==b) proves(a==b) { exact original(b,a); }
CPP

# SCHEMA-037, SCHEMA-038. No assumption that the divisor is nonzero.
cat > residues.cpp <<'CPP'
law period(@Z x,@Z d) proves(euclidMod(x+d,d)==euclidMod(x,d));
law multiple(@Z x,@Z d,@Z k) proves(euclidMod(x-d*k,d)==euclidMod(x,d));
law balanced(@Z x,@Z y,@Z d)
    proves(euclidMod(x+(euclidMod(y,d)<@Z(2)?euclidMod(y,d):euclidMod(y,d)-d),d)==euclidMod(x+y,d));
law shifted(@Z x,@Z y,@Z d,@Z z)
    expects((euclidMod(x,d)<@Z(2)?euclidMod(x,d):euclidMod(x,d)-d)==
            (euclidMod(y,d)<@Z(2)?euclidMod(y,d):euclidMod(y,d)-d))
    proves(euclidMod(z+x,d)==euclidMod(z+y,d));
law nested(@Z x,@Z d)
    proves((euclidMod(x+d,d)<@Z(1)?euclidMod(x+d,d):euclidMod(x+d,d)-d)==
           (euclidMod(x,d)<@Z(1)?euclidMod(x,d):euclidMod(x,d)-d));
CPP
"$cppl" -std=c++20 -c residues.cpp -o residues.o --cppl-emit-interface=residues.cppli
cp residues.cpp residues-use.cpp
echo 'law periodUse(@Z d,@Z x) proves(euclidMod(x+d,d)==euclidMod(x,d)) { exact period(x,d); }' >> residues-use.cpp
"$cppl" -std=c++20 -fsyntax-only residues-use.cpp --cppl-emit-evidence=residues.ev \
    --cppl-import-interface=residues.cppli --cppl-emit-projection=residues.ii
"$recheck" residues.ev > residues.log
grep -Fq '6 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 6 obligations' residues.log
test "$(grep -c '(residue 0)' residues.ev)" = 5
test "$(grep -c 'typed Law imported from .*residues.cppli' residues.ev)" = 5
grep -Fq '(specialize 0 ' residues.ev
if grep -Eq 'periodUse|balanced|euclidMod' residues.ii; then exit 1; fi
sed '6s/(euclidMod 0/(truncMod 0/' residues.ev > bad-period.ev
reject_artifact residues.ev bad-period.ev bad-period.log
sed '6s/(residue 0)/(residue 1)/' residues.ev > bad-residue.ev
reject_artifact residues.ev bad-residue.ev bad-residue.log
refuse 'kernel-rejection' <<'CPP'
law wrongPeriod(@Z x,@Z d) proves(euclidMod(x+@Z(1),d)==euclidMod(x,d));
CPP
refuse 'kernel-rejection' <<'CPP'
law wrongArm(@Z x,@Z d) proves(euclidMod((x<d?x:x-@Z(1)),d)==euclidMod(x,d));
CPP
refuse 'kernel-rejection' <<'CPP'
law truncating(@Z x,@Z d) proves(truncMod(x+d,d)==truncMod(x,d));
CPP
refuse 'kernel-rejection' <<'CPP'
law noCancellation(@Z x,@Z y,@Z d) expects(euclidMod(x,d)==euclidMod(y,d)) proves(x==y);
CPP

# SCHEMA-027, SCHEMA-028, SCHEMA-037, SCHEMA-038.
cat > models.cpp <<'CPP'
law natCut(@N a) proves(natSub(a,a)==@N(0));
law reuse(@N b) proves(natSub(b,b)==@N(0)) { exact natCut; }
law natZero(@N a) proves(natDiv(a,@N(0))==@N(0) && natMod(a,@N(0))==a);
law intZero(@Z a) proves(euclidDiv(a,@Z(0))==@Z(0) && euclidMod(a,@Z(0))==a &&
    truncDiv(a,@Z(0))==@Z(0) && truncMod(a,@Z(0))==a);
law nonnegative(@N n) proves(toInt(n)>=@Z(0));
law decision(@N n) proves(holds(decide(n>=@N(0))));
law decisionChoice(@Z n) proves((holds(decide(true))?n:@Z(9))==n);
law naturalPair(@N z) proves(natDiv(@N(7),@N(3))==@N(2) && natMod(@N(7),@N(3))==@N(1));
law signs0(@Z z) proves(euclidDiv(@Z(7),@Z(3))==@Z(2) && euclidMod(@Z(7),@Z(3))==@Z(1) &&
    truncDiv(@Z(7),@Z(3))==@Z(2) && truncMod(@Z(7),@Z(3))==@Z(1));
law signs1(@Z z) proves(euclidDiv(@Z(7),-@Z(3))==-@Z(2) && euclidMod(@Z(7),-@Z(3))==@Z(1) &&
    truncDiv(@Z(7),-@Z(3))==-@Z(2) && truncMod(@Z(7),-@Z(3))==@Z(1));
law signs2(@Z z) proves(euclidDiv(-@Z(7),@Z(3))==-@Z(3) && euclidMod(-@Z(7),@Z(3))==@Z(2) &&
    truncDiv(-@Z(7),@Z(3))==-@Z(2) && truncMod(-@Z(7),@Z(3))==-@Z(1));
law signs3(@Z z) proves(euclidDiv(-@Z(7),-@Z(3))==@Z(3) && euclidMod(-@Z(7),-@Z(3))==@Z(2) &&
    truncDiv(-@Z(7),-@Z(3))==@Z(2) && truncMod(-@Z(7),-@Z(3))==-@Z(1));
law signs4(@Z z) proves(euclidDiv(-@Z(6),-@Z(3))==@Z(2) && euclidMod(-@Z(6),-@Z(3))==@Z(0) &&
    truncDiv(-@Z(6),-@Z(3))==@Z(2) && truncMod(-@Z(6),-@Z(3))==@Z(0));
law signs5(@Z z) proves(euclidDiv(@Z(0),@Z(0))==@Z(0) && euclidMod(@Z(0),@Z(0))==@Z(0) &&
    truncDiv(@Z(0),@Z(0))==@Z(0) && truncMod(@Z(0),@Z(0))==@Z(0));
CPP
"$cppl" -std=c++20 -fsyntax-only models.cpp --cppl-emit-evidence=models.ev
"$recheck" models.ev > models.log
grep -Fq '14 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 14 obligations' models.log
test "$(grep -c '^PROVEN obligation typed:scalar:' models.log)" = 14
test "$(grep -c '(specialize ' models.ev)" = 1
grep -Fq '(euclidMod 0' models.ev
sed 's/(euclidDiv 0/(euclidMod 0/' models.ev > wrong-model.ev
reject_artifact models.ev wrong-model.ev wrong-model.log
grep -Fq 'scalar Law goal, proof or identity mismatch' wrong-model.log
refuse 'wrong model operand type' <<'CPP'
law bad(@N n) proves(truncDiv(n,n)==n);
CPP
refuse 'expected a Boolean value' <<'CPP'
law bad(@N n) proves(holds(n));
CPP
refuse 'expected natural' <<'CPP'
law bad(@Z z) proves(toInt(z)==z);
CPP
refuse 'kernel-rejection' <<'CPP'
law bad(@Z n) proves(euclidDiv(-@Z(6),@Z(3))==-@Z(3));
CPP
refuse 'kernel-rejection' <<'CPP'
law bad(@N n) proves(natMod(n,@N(0))==@N(0));
CPP

# SCHEMA-002, SCHEMA-028, SCHEMA-035, SCHEMA-036, SCHEMA-067.
cat > booleans.cpp <<'CPP'
law reflect(bool b) proves(holds(decide(b)) <==> b);
law applied() proves(holds(decide(decide(true))) <==> decide(true))
    { exact reflect(decide(true)); }
law literal() proves(holds(true));
law recall(bool b) expects(h : b) proves(b);
law complement(bool b) expects(h : !(b==decide(true))) proves(b==false);
law choice(bool x,bool y) proves(holds(x ? y : false) <==> (x && y));
law compare(bool x,bool y) proves(decide(x && y) == (y && x));
law through(bool x) expects(h : holds(x)) proves(x);
CPP
"$cppl" -std=c++20 -c booleans.cpp -o booleans.o --cppl-emit-evidence=booleans.ev \
    --cppl-emit-interface=booleans.cppli --cppl-emit-projection=booleans.ii
if grep -Eq 'reflect|complement|holds|decide' booleans.ii; then exit 1; fi
"$recheck" booleans.ev > booleans.log
grep -Fq '8 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 8 obligations' booleans.log
test "$(grep -c '^PROVEN obligation typed:scalar:' booleans.log)" = 8
test "$(grep -c '(specialize 0 (d' booleans.ev)" = 1
grep -Fq '(given 0 (holds 0 (ref 0)))' booleans.ev
sed '6s/(holds 0 (ref 0))/(holds 0 (ref 1))/' booleans.ev > dangling-bool.ev
reject_artifact booleans.ev dangling-bool.ev dangling-bool.log
sed '6s/(iff 0/(imp 0/' booleans.ev > changed-bool.ev
reject_artifact booleans.ev changed-bool.ev changed-bool.log
cp booleans.cpp consumer-bool.cpp
cat >> consumer-bool.cpp <<'CPP'
law again(bool c) expects(c) proves(c) { exact recall(c); }
CPP
"$cppl" -std=c++20 -fsyntax-only consumer-bool.cpp --cppl-import-interface=booleans.cppli \
    --cppl-emit-evidence=consumer-bool.ev
test "$(grep -c 'typed Law imported from .*booleans.cppli' consumer-bool.ev)" = 8
grep -Fq '(specialize 3 (d' consumer-bool.ev
"$recheck" consumer-bool.ev | grep -F '9 proven assumption-free'
refuse kernel-rejection <<'CPP'
law invalid(bool b) proves(holds(b));
CPP
refuse kernel-rejection <<'CPP'
law needs(bool b) expects(h : b) proves(b);
law missing(bool b) proves(b) { exact needs(b); }
CPP
refuse 'ambiguous intrinsic' <<'CPP'
law ambiguous(bool holds,bool b) proves(holds(b) ==> holds(b));
CPP
refuse 'ambiguous Boolean intrinsic' <<'CPP'
law base(bool b) proves(holds(b) ==> holds(b));
constexpr bool decide(bool b) { return !b; }
law shadow(bool b) proves(holds(decide(b)) ==> holds(decide(b))) { exact base(decide(b)); }
CPP
refuse "'holds' is not available to the formal core" <<'CPP'
constexpr bool holds(bool b) { return !b; }
law ordinary(bool b) proves(holds(b)==b);
CPP
refuse "'N::decide' is not available to the formal core" <<'CPP'
namespace N { constexpr bool decide(bool b) { return !b; } }
law qualified(bool b) proves(N::decide(b)==b);
CPP
cat > ordinary-bool.cpp <<'CPP'
pure bool decide(bool b) { return !b; }
law ordinary(bool b) proves(decide(b) == !b);
CPP
"$cppl" -std=c++20 -fsyntax-only ordinary-bool.cpp --cppl-emit-evidence=ordinary-bool.ev
if grep -Fq 'typed:scalar:' ordinary-bool.ev; then exit 1; fi
"$recheck" ordinary-bool.ev | grep -F '1 proven assumption-free'

# SCHEMA-005, SCHEMA-010, SCHEMA-028, SCHEMA-030, SCHEMA-032.
cat > branches.cpp <<'CPP'
@def readOrZero(@Seq<@Z> s,@N i) : @Z = branch(i<size(s),h,at(s,i,h),@Z(0));
law read(@Seq<@Z> s,@N i)
    proves(readOrZero(s,i)==branch(i<size(s),p,at(s,i,p),@Z(0)));
law forward(@N i,@Seq<@Z> s)
    proves(readOrZero(s,i)==branch(i<size(s),q,at(s,i,q),@Z(0))) { exact read(s,i); }
law nested(@Map<@N,@Z> m,@Seq<@Z> s,@N k)
    proves(branch(contains(m,k),h,branch(k<size(s),p,at(s,k,p),at(m,k,h)),@Z(0))==
           branch(contains(m,k),a,branch(k<size(s),b,at(s,k,b),at(m,k,a)),@Z(0)));
law decision(@Prop P,@N i,@N j) expects(i<j) proves(holds(decide(i<j)));
law reflected(@Prop P,bool b) expects(holds(b)) proves(holds(decide(holds(b))));
law promotion(@Type T,@N n) proves(toInt(n)==toInt(n));
CPP
"$cppl" -std=c++20 -fsyntax-only branches.cpp --cppl-emit-evidence=branches.ev
"$recheck" branches.ev > branches.log
grep -Fq '6 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 6 obligations' branches.log
test "$(grep -c '(forall_elim ' branches.ev)" = 1
grep -Fq '(case_witness 1)' branches.ev
sed 's/(case_witness 1)/(case_witness 0)/' branches.ev > mixed-branches.ev
reject_artifact branches.ev mixed-branches.ev mixed-branches.log
grep -Fq 'mismatched index proof' mixed-branches.log
refuse 'mismatched index proof' <<'CPP'
law bad(@Seq<@Z> s,@N i) proves(branch(i<size(s),h,@Z(0),at(s,i,h))==@Z(0));
CPP
refuse 'missing lexical witness' <<'CPP'
law bad(@Seq<@Z> s,@N i) proves(branch(i<size(s),h,at(s,i,h),@Z(0))==at(s,i,h));
CPP
refuse 'mismatched membership proof' <<'CPP'
law bad(@Map<@N,@Z> m,@N i,@N j)
    proves(branch(contains(m,i),h,at(m,j,h),@Z(0))==@Z(0));
CPP
refuse 'unsupported decision' <<'CPP'
law bad(@Prop P) proves(holds(decide(P))==>P);
CPP
refuse 'unsupported decision' <<'CPP'
law bad(@Prop P,@Set<@N> s,@N i) proves(holds(decide(contains(s,i)))==>P);
CPP
refuse 'expected a Boolean value' <<'CPP'
law bad(@Prop P) proves(holds(P));
CPP
refuse 'expected natural' <<'CPP'
law bad(@Type A,@Z n) proves(toInt(n)==n);
CPP

# SCHEMA-027, SCHEMA-030, SCHEMA-066 through SCHEMA-069.
cat > observations.cpp <<'CPP'
law grow(@Fn<@Z,@Z> f,@Z x) proves(f(x)<=f(x)+@Z(1));
law switched(@Z x,@Fn<@Z,@Z> g) proves(g(x)<=g(x)+@Z(1)) { exact grow(g,x); }
law coordinates(@Type T,@Fn<T,T,@N> op,T x,T y) proves(op(x,y)>=@N(0));
law congruent(@Fn<@Z,@Z> f,@Z x) proves(f(x+@Z(0))==f(x));
law paired(@Fn<@Z,@Z,@Z> f,@Z x,@Z y,@Z z) expects(x==y) proves(f(x,z)<=f(y,z));
law nested(@Fn<@Z,@Z> f,@Fn<@Z,@Z> g,@Z x,@Z y) expects(x==y) proves(f(g(x))<=f(g(y)));
law bounds(@N n,@Fin<n> i) proves(value(i)+@N(1)<=n);
law quantified(@Fn<@N,@N> f) proves(forall (@N x) { f(x)+@N(1)>f(x) });
law small(@Fn<@N,@N> f,@N x,@N y) expects(f(x)<=y) proves(f(x)<y+@N(1));
law domain(@N y,@Fn<@N,@N> g,@N x) expects(g(x)<y) proves(g(x)<y+@N(1)) { exact small(g,x,y); }
law seqRead(@Seq<@Z> s,@N i) expects(h:i<size(s)) proves(at(s,i,h)-at(s,i,h)==@Z(0));
law lengths(@N n,@Sized<@N,n> s) proves(n<=size(s));
CPP
"$cppl" -std=c++20 -c observations.cpp -o observations.o --cppl-emit-interface=observations.cppli \
    --cppl-emit-evidence=observations.ev
"$recheck" observations.ev > observations.log
grep -Fq '12 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 12 obligations' observations.log
test "$(grep -c '^PROVEN obligation typed:scalar:' observations.log)" = 12
test "$(grep -c '(numeric 0' observations.ev)" = 12
grep -Fq '(forall_elim 0 (d' observations.ev
grep -Fq '(forall_elim 8 (d' observations.ev
cp observations.cpp caller.cpp
"$cppl" -std=c++20 -c caller.cpp -o caller.o --cppl-import-interface=observations.cppli \
    --cppl-emit-evidence=caller.ev
"$recheck" caller.ev > caller.log
grep -Fq '12 proven assumption-free' caller.log
test "$(grep -c 'typed Law imported from' caller.ev)" = 12
for edit in '6s/(add 0/(sub 0/' '11s/(call 1/(call 0/' '15s/(forall_elim 8/(forall_elim 1/' '6d'; do
    sed "$edit" observations.ev > changed.ev
    reject_artifact observations.ev changed.ev changed.log
    grep -Eq 'identity mismatch|missing or cyclic typed Law dependency' changed.log
done
refuse 'kernel-rejection' <<'CPP'
law bad(@Fn<@Z,@Z> f,@Fn<@Z,@Z> g,@Z x) proves(f(x)<=g(x));
CPP
refuse 'kernel-rejection' <<'CPP'
law bad(@Fn<@Z,@Z,@Z> f,@Z x,@Z y) proves(f(x,y)<=f(x,x));
CPP
refuse 'kernel-rejection' <<'CPP'
law bad(@Fn<@Z,@Z,@Z> f,@Z x,@Z y) proves(f(x,y)<=f(y,x));
CPP
refuse 'kernel-rejection' <<'CPP'
law small(@Fn<@N,@N> f,@N x,@N y) expects(f(x)<=y) proves(f(x)<y+@N(1));
law bad(@Fn<@N,@N> f,@N x,@N y) proves(f(x)<y+@N(1)) { exact small(f,x,y); }
CPP
refuse 'expected equal numeric operands' <<'CPP'
law bad(@Fn<@N,@N> f,@N x) proves(f(x)-f(x)==@N(0));
CPP
refuse 'expected equal numeric operands' <<'CPP'
law bad(@Type A,@Fn<A,@N> f,A x) proves(f(x)+@Z(0)==f(x));
CPP
refuse 'expected a scalar proposition' <<'CPP'
law bad(@Prop P,@N n) proves((n<=n) && (P || !P));
CPP

# SCHEMA-027, SCHEMA-029, SCHEMA-038, SCHEMA-068. No numeric coding of
# an opaque coordinate, and no Boolean decision for a proposition.
cat > mixed.cpp <<'CPP'
@def cut(@N n) : @N = natMod(n,@N(0));
law total(@Type A,@Fn<A,@N> f,A x) proves(natMod(f(x),@N(0))==f(x));
law viaHelper(@Type A,@Fn<A,@N> f,A x) proves(cut(f(x))==f(x));
law zeroDiv(@Type A,@Fn<A,@N> f,A x) proves(natDiv(f(x),@N(0))==@N(0));
law trunc(@Type A,@Fn<A,@Z> f,A x) proves(truncMod(f(x),@Z(0))==f(x));
law euclidean(@Type A,@Fn<A,@Z> f,A x) proves(euclidDiv(f(x),@Z(0))==@Z(0));
law mixed(@Type A,@Fn<A,@N> f,A x,A y) expects(x==y) proves(f(x)<=f(y));
law path(@Type A,@Fn<A,@N> f,A x,A y,A z) expects(x==y && z==y)
    proves(f(x)<=f(z)) { exact mixed(f,x,z); }
law same(@Type A,@Fn<A,@N> f,A x,A y,A z) expects(x==y && z==y) proves(f(x)<=f(z));
law shadow(@Prop P,@N n) expects(P) proves(P && n<=n);
law present(@Type A,@Fn<A,@Prop> p,A x,A y,@N i) expects(x==y && p(x)) proves(p(y) && i<=i);
law both(@Type A,@Fn<A,@Z,@Z> f,A x,A y,@Z i,@Z j) expects(x==y && i==j) proves(f(x,i)<=f(y,j));
law reverse(@Type A,@Fn<@Z,A,@Z> f,A x,A y,@Z i,@Z j) expects(x==y && i==j) proves(f(i,x)<=f(j,y));
law constant(@Type A,@Fn<A,@Z,@Z> f,A x,@Z i,@Z j) expects(i==j) proves(f(x,i)<=f(x,j));
law neg(@Type A,@Fn<A,@Z> f,A x) proves(truncDiv(f(x),@Z(0))==@Z(0));
law mod(@Type A,@Fn<A,@Z> f,A x) proves(euclidMod(f(x),@Z(0))==f(x));
law closed(@Type A,@Fn<A,@N> f,A x) proves(natSub(f(x),f(x))==@N(0));
CPP
"$cppl" -std=c++20 -fsyntax-only mixed.cpp --cppl-emit-evidence=mixed.ev
"$recheck" mixed.ev > mixed.log
grep -Fq '16 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 16 obligations' mixed.log
test "$(grep -c '^PROVEN obligation typed:scalar:' mixed.log)" = 16
test "$(grep -c '(numeric 1 ' mixed.ev)" = 3
test "$(grep -c '(forall_elim 5 (d' mixed.ev)" = 1
for edit in 's/(numeric 1 /(numeric 2 /' 's/(numeric 1 /(numeric 0 /' 's/(natMod 0 /(natDiv 0 /' \
            '11s/(eq 0 (ref 2) (ref 3))/(eq 0 (ref 2) (ref 2))/'; do
    sed "$edit" mixed.ev > bad-mixed.ev
    reject_artifact mixed.ev bad-mixed.ev bad-mixed.log
done
refuse 'kernel-rejection' <<'CPP'
law wrong(@Type A,@Fn<A,@N> f,A x,A y) proves(f(x)<=f(y));
CPP
refuse 'kernel-rejection' <<'CPP'
law wrong(@Type A,@Fn<A,@N,@N> f,A x,A y,@N i,@N j) expects(x==y) proves(f(x,i)<=f(y,j));
CPP
refuse 'kernel-rejection' <<'CPP'
law wrong(@Type A,@Fn<A,@N,@N> f,A x,A y,@N i,@N j) expects(i==j) proves(f(x,i)<=f(y,j));
CPP
refuse 'unproved non-scalar observation equality' <<'CPP'
law wrong(@Type A,A x,A y,@N i) proves(x==y && i<=i);
CPP
grep -Fq '[kernel-rejection]' error
refuse 'unproved non-scalar observation equality' <<'CPP'
law wrong(@Type A,@Fn<A,@N> f,A x,A y) expects(x==y || true) proves(f(x)<=f(y));
CPP
refuse 'expected a scalar proposition' <<'CPP'
law wrong(@Prop P,@Prop Q,@N i) expects(P) proves(Q && i<=i);
CPP
refuse 'expected a scalar proposition' <<'CPP'
law wrong(@Prop P,@N i) expects(false ==> P) proves(P && i<=i);
CPP
refuse 'wrong model operand type' <<'CPP'
law wrong(@Type A,@Fn<A,@Z> f,A x) proves(natMod(f(x),@Z(0))==f(x));
CPP
refuse 'model operation arity mismatch' <<'CPP'
law wrong(@Type A,@Fn<A,@Z> f,A x) proves(euclidDiv(f(x))==f(x));
CPP
refuse 'kernel-rejection' <<'CPP'
law wrong(@Type A,@Fn<A,@Z> f,A x) proves(truncMod(f(x),@Z(0))==@Z(0));
CPP

# CXXTYPE-016. Equal observations never justify the reverse implication.
cat > relations.cpp <<'CPP'
law sequence(@Seq<@Z> xs,@Seq<@Z> ys) expects(xs==ys) proves(size(xs)==size(ys));
law sequenceUse(@Seq<@Z> a,@Seq<@Z> b) expects(a==b) proves(size(b)==size(a))
    { exact sequence(b,a); }
law chain(@Type T,T x,T y,T z,T w) expects(x==y && z==y && z==w) proves(w==x);
law relation(@Set<@N> a,@Set<@N> b,@Set<@N> c,@N i,@N j)
    expects(a==b && c==b && i==j && contains(a,i)) proves(contains(c,j));
law mapKey(@Map<@N,@Z> a,@Map<@N,@Z> b,@N i,@N j)
    expects(a==b && j==i && contains(a,i)) proves(contains(b,j));
law mapValue(@Map<@N,@Z> a,@Map<@N,@Z> b,@N i,@N j)
    expects(a==b && j==i, h:contains(a,i), k:contains(b,j)) proves(at(a,i,h)==at(b,j,k));
law readValue(@Seq<@Z> a,@Seq<@Z> b,@N i,@N j)
    expects(a==b && i==j, h:i<size(a), k:j<size(b)) proves(at(a,i,h)==at(b,j,k));
law observed(@Type T,@Fn<T,T> f,T x,T y)
    expects(f(x)==f(y)) proves(f(y)==f(x));
law transitive(@Type A,@Type B,@Fn<A,B> f,A x,A y,A z)
    expects(x==z && y==z) proves(f(x)==f(y));
CPP
"$cppl" -std=c++20 -fsyntax-only relations.cpp --cppl-emit-evidence=relations.ev
"$recheck" relations.ev > relations.log
grep -Fq '9 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 9 obligations' relations.log
test "$(grep -c '(typed_law ' relations.ev)" = 9
grep -Fq '(forall_elim 0 (d' relations.ev
sed '9s/(ref 4)/(ref 3)/' relations.ev > altered.ev
reject_artifact relations.ev altered.ev altered.log
grep -Fq 'identity mismatch' altered.log
refuse kernel-rejection <<'CPP'
law bad(@Seq<@Z> a,@Seq<@Z> b) expects(size(a)==size(b)) proves(a==b);
CPP
refuse kernel-rejection <<'CPP'
law bad(@Set<@N> a,@Set<@N> b,@N i,@N j)
    expects(a==b && contains(a,i)) proves(contains(b,j));
CPP
refuse kernel-rejection <<'CPP'
law bad(@Set<@N> a,@Set<@N> b,@N i)
    expects(contains(a,i)) proves(contains(b,i));
CPP
refuse kernel-rejection <<'CPP'
law bad(@Map<@N,@Z> a,@Map<@N,@Z> b,@N k)
    expects(contains(a,k) && contains(b,k)) proves(a==b);
CPP
refuse kernel-rejection <<'CPP'
law bad(@Map<@N,@Z> a,@Map<@N,@Z> b,@N i,@N j)
    expects(a==b, h:contains(a,i), k:contains(b,j)) proves(at(a,i,h)==at(b,j,k));
CPP
refuse kernel-rejection <<'CPP'
law bad(@Seq<@Z> a,@Seq<@Z> b,@N i)
    expects(h:i<size(a), k:i<size(b), at(a,i,h)==at(b,i,k)) proves(a==b);
CPP
refuse kernel-rejection <<'CPP'
law bad(@Type A,A x,A y,A z) expects(x==y || y==z) proves(x==z);
CPP
refuse kernel-rejection <<'CPP'
law bad(@Type A,A x,A y,A z,A w) expects(x==y && z==w) proves(x==w);
CPP

# SCHEMA-029, SCHEMA-030, SCHEMA-060, CXXTYPE-016. Only a proof
# covering the whole domain justifies collection equality.
cat > whole.cpp <<'CPP'
law setEq(@Set<@N> a,@Set<@N> b)
    expects(forall(@N k){contains(a,k) <==> contains(b,k)}) proves(a==b);
law subsetBoth(@Set<@Z> a,@Set<@Z> b)
    expects(forall(@Z i){contains(a,i) ==> contains(b,i)},
            forall(@Z j){contains(b,j) ==> contains(a,j)}) proves(b==a);
law mapEq(@Map<@N,@Z> a,@Map<@N,@Z> b)
    expects(forall(@N k){contains(a,k) <==> contains(b,k)},
            forall(@N i){branch(contains(a,i),p,at(a,i,p),@Z(0))==
                         branch(contains(b,i),q,at(b,i,q),@Z(0))}) proves(a==b);
law seqEq(@Seq<@Z> a,@Seq<@Z> b)
    expects(size(a)==size(b), forall(@N i){branch(i<size(a),p,at(a,i,p),@Z(0))==
                                            branch(i<size(b),q,at(b,i,q),@Z(0))}) proves(b==a);
law sizedEq(@N n,@Sized<@N,n> a,@Sized<@N,n> b)
    expects(forall(@N i){branch(i<size(a),p,at(a,i,p),@N(0))==
                         branch(i<size(b),q,at(b,i,q),@N(0))}) proves(heq(a,b));
law booleanMap(@Map<@Z,bool> a,@Map<@Z,bool> b)
    expects(forall(@Z i){(contains(a,i) <==> contains(b,i)) &&
             (branch(contains(b,i),p,at(b,i,p),decide(false))==branch(contains(a,i),q,at(a,i,q),decide(false)))})
    proves(a==b);
law setUnderBinder(@Set<@N> a)
    proves(forall(@Set<@N> b){(forall(@N j){contains(b,j) <==> contains(a,j)}) ==> a==b});
CPP
"$cppl" -std=c++20 -c whole.cpp -o whole.o --cppl-emit-interface=whole.cppli
cp whole.cpp imported-whole.cpp
cat >> imported-whole.cpp <<'CPP'
law setUse(@Set<@N> a,@Set<@N> b)
    expects(forall(@N k){contains(b,k) <==> contains(a,k)}) proves(b==a)
    { exact setEq(b,a); }
law mapUse(@Map<@N,@Z> a,@Map<@N,@Z> b)
    expects(forall(@N k){contains(b,k) <==> contains(a,k)},
            forall(@N i){branch(contains(b,i),p,at(b,i,p),@Z(0))==
                         branch(contains(a,i),q,at(a,i,q),@Z(0))}) proves(b==a)
    { exact mapEq(b,a); }
law seqUse(@Seq<@Z> a,@Seq<@Z> b)
    expects(size(a)==size(b), forall(@N i){branch(i<size(a),p,at(a,i,p),@Z(0))==
                                            branch(i<size(b),q,at(b,i,q),@Z(0))}) proves(b==a)
    { exact seqEq(a,b); }
CPP
"$cppl" -std=c++20 -fsyntax-only imported-whole.cpp --cppl-import-interface=whole.cppli \
    --cppl-emit-evidence=whole.ev
"$recheck" whole.ev > whole.log
grep -Fq '10 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 10 obligations' whole.log
test "$(grep -c '^PROVEN obligation typed:' whole.log)" = 10
test "$(grep -c 'typed Law imported from .*whole.cppli' whole.ev)" = 7
for prior in 0 2 3; do
    grep -Fq "(forall_elim $prior (d" whole.ev
done
sed '6s/(iff 0/(imp 0/' whole.ev > one-way.ev
reject_artifact whole.ev one-way.ev one-way.log
sed '8s/(case_witness 0)/(case_witness 1)/' whole.ev > missing-read.ev
reject_artifact whole.ev missing-read.ev missing-read.log
sed '9s/(size 0 (ref 1))/(size 0 (ref 0))/' whole.ev > other-length.ev
reject_artifact whole.ev other-length.ev other-length.log
refuse kernel-rejection <<'CPP'
law oneWay(@Set<@N> a,@Set<@N> b)
    expects(forall(@N i){contains(a,i) ==> contains(b,i)}) proves(a==b);
CPP
refuse kernel-rejection <<'CPP'
law reverseOnly(@Set<@N> a,@Set<@N> b)
    expects(forall(@N i){contains(b,i) ==> contains(a,i)}) proves(a==b);
CPP
refuse kernel-rejection <<'CPP'
law fixedKey(@Set<@Z> a,@Set<@Z> b,@Z k)
    expects(forall(@Z i){contains(a,k) <==> contains(b,k)}) proves(a==b);
CPP
refuse kernel-rejection <<'CPP'
law alternate(@Set<@N> a,@Set<@N> b)
    expects(forall(@N i){(contains(a,i) <==> contains(b,i)) || true}) proves(a==b);
CPP
refuse kernel-rejection <<'CPP'
law singleKey(@Set<@N> a,@Set<@N> b)
    expects(exists(@N i){contains(a,i) <==> contains(b,i)}) proves(a==b);
CPP
refuse kernel-rejection <<'CPP'
law keysOnly(@Map<@N,@Z> a,@Map<@N,@Z> b)
    expects(forall(@N k){contains(a,k) <==> contains(b,k)}) proves(a==b);
CPP
refuse kernel-rejection <<'CPP'
law missingKeys(@Map<@N,@Z> a,@Map<@N,@Z> b)
    expects(forall(@N i){branch(contains(a,i),p,at(a,i,p),@Z(0))==
                         branch(contains(b,i),q,at(b,i,q),@Z(0))}) proves(a==b);
CPP
refuse kernel-rejection <<'CPP'
law wrongValue(@Map<@N,@Z> a,@Map<@N,@Z> b)
    expects(forall(@N k){contains(a,k) <==> contains(b,k)},
            forall(@N i){branch(contains(a,i),p,at(a,i,p),@Z(0))==
                         branch(contains(b,i),q,@Z(0),@Z(0))}) proves(a==b);
CPP
refuse kernel-rejection <<'CPP'
law wrongSlot(@Map<@N,@Z> a,@Map<@N,@Z> b,@N k)
    expects(forall(@N j){contains(a,j) <==> contains(b,j)},
            forall(@N i){branch(contains(a,k),p,at(a,k,p),@Z(0))==
                         branch(contains(b,k),q,at(b,k,q),@Z(0))}) proves(a==b);
CPP
refuse kernel-rejection <<'CPP'
law missingLength(@Seq<@Z> a,@Seq<@Z> b)
    expects(forall(@N i){branch(i<size(a),p,at(a,i,p),@Z(0))==
                         branch(i<size(b),q,at(b,i,q),@Z(0))}) proves(a==b);
CPP
refuse kernel-rejection <<'CPP'
law wrongCollection(@Seq<@Z> a,@Seq<@Z> b,@Seq<@Z> c)
    expects(size(a)==size(b), forall(@N i){branch(i<size(a),p,at(a,i,p),@Z(0))==
                                            branch(i<size(c),q,at(c,i,q),@Z(0))}) proves(a==b);
CPP
refuse 'different choice arm types' <<'CPP'
law guardedEq(@Map<@Z,bool> a,@Map<@Z,bool> b)
    expects(forall(@Z i){(contains(a,i) <==> contains(b,i)) &&
             (branch(contains(b,i),p,at(b,i,p),@Z(0))==branch(contains(a,i),q,at(a,i,q),@Z(0)))})
    proves(a==b);
CPP

# SCHEMA-004, SCHEMA-025, SCHEMA-026, SCHEMA-066. Function results
# can witness an existential, including one with no bound value of T.
cat > predicates.cpp <<'CPP'
@structure Tests(@Type T) { @Fn<T,@Prop> p; @Fn<T,@Prop> q; T unit; }
law predicate(@Type T,@Fn<T,@Prop> p,T x,T y) expects(p(x) && y==x) proves(p(y));
law project(@Type A,@Instance<Tests<A>> d,A a,A b) expects(d.p(a) && a==b) proves(d.p(b))
    { exact predicate(d.p,a,b); }
law sameField(@Type T,@Instance<Tests<T>> d,T x,T y) expects(d.p(x) && x==y) proves(d.p(y));
law tuple(@Type T,@Fn<T,T,@Prop> f,T x,T y,T z) expects(x==z && y==z && f(x,y)) proves(f(y,x));
law boolEq(@Prop P,bool a,bool b) expects(a==b && holds(b)) proves(holds(a));
law image(@Type A,@Type T,@Fn<A,T> f,A x) proves(exists (T y){y==f(x)});
law imageUse(@Type T,@Fn<T,T> f,T x) proves(exists (T y){y==f(x)}) { exact image(f,x); }
law result(@Type A,@Type T,@Fn<A,T> f,@Fn<T,@Prop> p,A x)
    expects(forall (T y){p(y)}) proves(p(f(x)));
law step(@Type T,@Fn<T,T> f,@Fn<T,@Prop> p,T x)
    expects(forall (T a){p(a)==>p(f(a))},p(f(x))) proves(p(f(f(x))));
law witness(@Type A,@Type T,@Fn<A,T> f,@Fn<T,@Prop> p,A x)
    expects(p(f(x))) proves(exists (T y){p(y)});
law member(@Type T,@Instance<Tests<T>> d) proves(exists(T x){x==d.unit});
CPP
"$cppl" -std=c++20 -fsyntax-only predicates.cpp --cppl-emit-evidence=predicates.ev
"$recheck" predicates.ev > predicates.log
grep -Fq '11 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 11 obligations' predicates.log
test "$(grep -c '(forall_elim ' predicates.ev)" = 2
sed '8s/(field_at 0)/(field_at 1)/' predicates.ev > changed.ev
reject_artifact predicates.ev changed.ev changed.log
grep -Fq 'identity mismatch' changed.log
refuse kernel-rejection <<'CPP'
law bad(@Type A,@Fn<A,@Prop> p,@Fn<A,@Prop> q,A x) expects(p(x)) proves(q(x));
CPP
refuse kernel-rejection <<'CPP'
@structure Tests(@Type T) { @Fn<T,@Prop> p; @Fn<T,@Prop> q; }
law bad(@Type T,@Instance<Tests<T>> d,T x) expects(d.p(x)) proves(d.q(x));
CPP
refuse kernel-rejection <<'CPP'
law bad(@Type A,@Fn<A,A,@Prop> p,A x,A y) expects(p(x,y)) proves(p(x,x));
CPP
refuse kernel-rejection <<'CPP'
law bad(@Type T,@Fn<T,T> f) proves(exists(T x){x==f(x)});
CPP
refuse kernel-rejection <<'CPP'
law bad(@Type T,@Type U,@Fn<T,U> f,@Fn<U,@Prop> p,T x,T y)
    expects(p(f(x))) proves(p(f(y)));
CPP
refuse kernel-rejection <<'CPP'
law bad(@Type T,@Fn<T,T> f,@Fn<T,@Prop> p,T x)
    expects(p(f(x))) proves(forall (T y){p(y)});
CPP

# Rules 6 and 13. Neither branch may supply evidence to its sibling.
cat > cases.cpp <<'CPP'
law flip(@Prop P,@Prop Q) expects(P || Q) proves(Q || P);
law forwarded(@Prop A,@Prop B) expects(B || A) proves(A || B) { exact flip(B,A); }
law common(@Prop P,@Prop Q,@Prop R) expects(P || Q,P ==> R,Q ==> R) proves(R);
law nestedCases(@Prop P,@Prop Q,@Prop R) expects(P || (Q || R)) proves((R || Q) || P);
law applyTwice(@Prop P,@Prop Q,@Prop R) expects(P ==> Q ==> R,P,Q) proves(R);
law projectAfter(@Prop P,@Prop Q,@Prop R) expects(P ==> (Q && R),P) proves(R);
law derivedSplit(@Prop P,@Prop Q,@Prop R) expects(P ==> (Q || R),P) proves(R || Q);
law contradiction(@Prop P,@Prop Q) expects(P,!P) proves(Q);
CPP
"$cppl" -std=c++20 -fsyntax-only cases.cpp --cppl-emit-evidence=cases.ev
"$recheck" cases.ev > cases.log
grep -Fq '8 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 8 obligations' cases.log
grep -Fq '(forall_elim 0 (d' cases.ev
test "$(grep -c '(or_elim ' cases.ev)" -ge 4
grep -Fq '(implies_elim ' cases.ev
for edit in '6s/(hyp 0) right/(hyp 0) left/' '6s/(hyp 0) left/(hyp 0) right/' '6s/(hyp 0)/(hyp 1)/'; do
    sed "$edit" cases.ev > damaged-case.ev
    reject_artifact cases.ev damaged-case.ev reject.log
done
refuse kernel-rejection <<'CPP'
law bad(@Prop P,@Prop Q,@Prop R) expects(P || Q,P ==> R) proves(R);
CPP
refuse kernel-rejection <<'CPP'
law bad(@Prop P,@Prop Q,@Prop R) expects(P ==> Q ==> R,P) proves(R);
CPP
refuse kernel-rejection <<'CPP'
law bad(@Prop P,@Prop Q) expects(P || Q) proves(P);
CPP
refuse kernel-rejection <<'CPP'
law bad(@Prop P,@Prop Q) expects(P ==> Q,Q ==> P) proves(P);
CPP

# A nested assumption may justify a second elimination of the same arrow.
cat > nested-proof.cpp <<'CPP'
law noFixedPoint(@Prop P) proves(!(P <==> !P));
law reversed(@Prop P) proves(!(!P <==> P));
law impossible(@Prop P) expects(P ==> !P,!P ==> P) proves(false);
CPP
"$cppl" -std=c++20 -c nested-proof.cpp -o nested-proof.o --cppl-emit-interface=nested-proof.cppli
cp nested-proof.cpp nested-use.cpp
cat >> nested-use.cpp <<'CPP'
law used(@Prop P,@Prop Q) proves(!((P && Q) <==> !(P && Q))) { exact noFixedPoint(P && Q); }
CPP
"$cppl" -std=c++20 -fsyntax-only nested-use.cpp --cppl-import-interface=nested-proof.cppli \
    --cppl-emit-evidence=nested-proof.ev
"$recheck" nested-proof.ev > nested-proof.log
grep -Fq '4 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 4 obligations' nested-proof.log
test "$(grep -c 'typed Law imported from .*nested-proof.cppli' nested-proof.ev)" = 3
grep -Fq '(forall_elim 0 (d' nested-proof.ev
sed '6s/(hyp 1)/(hyp 0)/' nested-proof.ev > captured.ev
reject_artifact nested-proof.ev captured.ev captured.log
refuse kernel-rejection <<'CPP'
law cycle(@Prop P,@Prop Q) expects(P ==> Q,Q ==> P,Q ==> !P) proves(false);
CPP
refuse kernel-rejection <<'CPP'
law classical(@Prop P,@Prop Q) expects(P ==> Q,!P ==> Q) proves(Q);
CPP

# SCHEMA-007. Enumerate the declared constructors, never a set of examples.
cat > split.cpp <<'CPP'
@inductive Color { Red; Blue; }
@inductive Light { Stop; Wait; Go; }
@inductive Count { Zero; Succ(Count); }
@def invert(Color c) : Color = match(c){Red=>Blue,Blue=>Red};
@def advance(Light c) : Light = match(c){Wait=>Go,Stop=>Wait,Go=>Stop};
law flipTwice(Color c) proves(invert(invert(c))==c);
law again(Color x) proves(invert(invert(x))==x) { exact flipTwice(x); }
law flipChanges(Color x) proves(invert(x)!=x);
law cycle(Light a) proves(advance(advance(advance(a)))==a);
law exhaustive(Color c) proves(c==Red || c==Blue);
law pair(Color a,Color b) proves(a==b || invert(a)==b);
law quantified(Color unused) proves(forall(Color c){invert(invert(c))==c});
law withPremise(Color c) expects(c!=Red) proves(c==Blue);
law mapped(@Type T,@Fn<Color,T> f,Color c) proves(f(invert(invert(c)))==f(c));
law unroll(Count c) proves(c==Zero || Succ(match(c){Zero=>Zero,Succ(p)=>p})==c);
law guarded(Count c) expects(c!=Zero) proves(Succ(match(c){Succ(p)=>p,Zero=>Zero})==c);
law underBinder(Count c) proves(forall(Count x){x==Zero || Succ(match(x){Zero=>Zero,Succ(p)=>p})==x});
CPP
"$cppl" -std=c++20 -fsyntax-only split.cpp --cppl-emit-evidence=split.ev
"$recheck" split.ev > split.log
grep -Fq '12 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 12 obligations' split.log
test "$(grep -c '(cases 0)' split.ev)" = 11
test "$(grep -c '(forall_elim 0 (d' split.ev)" = 1
sed '6s/(cases 0)/(cases 1)/' split.ev > damaged-split.ev
reject_artifact split.ev damaged-split.ev damaged-split.log
grep -Fq 'malformed structural case request' damaged-split.log
refuse 'typed Law is not proven' <<'CPP'
@inductive Light { Stop; Wait; Go; }
law bad(Light a) proves(a==Stop || a==Wait);
CPP
refuse 'typed Law is not proven' <<'CPP'
@inductive Light { Stop; Wait; Go; }
law bad(Light a) proves(a==Go || a==Wait);
CPP
refuse 'typed Law is not proven' <<'CPP'
@inductive Count { Zero; Succ(Count); }
law bad(Count c) proves(Succ(match(c){Zero=>Zero,Succ(p)=>p})==c);
CPP
refuse 'typed Law is not proven' <<'CPP'
@inductive Count { Zero; Succ(Count); }
law bad(Count c) expects(c!=Zero) proves(c==Succ(Zero));
CPP

# SPEC: SCHEMA-070 SCHEMA-071 SCHEMA-072 SCHEMA-073 SCHEMA-074 SCHEMA-075
# PROOF-008 PROOF-010 PROOF-012 PROOF-013 PROOF-015 PROOF-016.
# A written proof is a cut over claims that are each checked on their own.
cat > bodies.cpp <<'CPP'
law first(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T x) expects(forall(T a){P(a)==>Q(a)},P(x)) proves(Q(x));
law second(@Type T,@Fn<T,@Prop> Q,@Fn<T,@Prop> R,T x) expects(forall(T a){Q(a)==>R(a)},Q(x)) proves(R(x));
law both(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,@Fn<T,@Prop> R,T x)
    expects(forall(T a){P(a)==>Q(a)},forall(T a){Q(a)==>R(a)},P(x)) proves(R(x))
{
    let h : Q(x) = first(P,Q,x);
    exact second(Q,R,x);
}
law chain(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,@Fn<T,@Prop> R)
    expects(pq : forall(T a){P(a)==>Q(a)},qr : forall(T a){Q(a)==>R(a)})
    proves(forall(T a){P(a)==>R(a)})
{
    assume hp : P(a);
    let step : P(a)==>Q(a) = pq(a);
    let hq : Q(a) = { exact step; }
    let last : Q(a)==>R(a) = qr(a);
}
law symm(@Type T,@Fn<T,T,@Prop> R)
    expects(s : forall(T a,T b){R(a,b)==>R(b,a)})
    proves(forall(T x,T y){R(x,y)==>R(y,x)})
{
    assume h : R(x,y);
    exact s(x,y);
}
law nested(@Prop A,@Prop B,@Prop C) expects(ab : A==>B,bc : B==>C) proves(A==>C)
{
    assume a : A;
    let c : C = {
        let b : B = { exact ab; }
        exact bc;
    }
    exact c;
}
law negation(@Prop A,@Prop B) expects(ab : A==>B,nb : !B) proves(!A)
{
    assume a : A;
    let b : B = { exact ab; }
    exact nb;
}
law cancel(@Type T,@Fn<T,T,T> op,@Fn<T,T> inv,T e,T a,T b,T c)
    expects(assoc : forall(T x,T y,T z){op(op(x,y),z)==op(x,op(y,z))},
            lid : forall(T x){op(e,x)==x},linv : forall(T x){op(inv(x),x)==e},h : op(a,b)==op(a,c))
    proves(b==c)
{
    let s1 : op(inv(a),op(a,b))==op(inv(a),op(a,c)) = { }
    let s2 : op(op(inv(a),a),b)==op(inv(a),op(a,b)) = assoc(inv(a),a,b);
    let s3 : op(op(inv(a),a),c)==op(inv(a),op(a,c)) = assoc(inv(a),a,c);
    let s4 : op(inv(a),a)==e = linv(a);
    let s5 : op(e,b)==b = lid(b);
    let s6 : op(e,c)==c = lid(c);
    let s7 : op(op(inv(a),a),b)==op(e,b) = { }
    let s8 : op(op(inv(a),a),c)==op(e,c) = { }
}
law partial(@Type T,@Fn<T,T,@Prop> R,T x) expects(h : forall(T a,T b){R(a,b)}) proves(forall(T b){R(x,b)})
{ exact h(x); }
law shadowed(@Type T,@Fn<T,@Prop> P) expects(all : forall(T a){P(a)}) proves(forall(T a){P(a)})
{
    let here : P(a) = all(a);
    exact here;
}
law unnamed(@Prop A,@Prop B) expects(A,ab : A==>B) proves(B)
{
    assume a : A;
    apply ab;
}
law same(@Type T,@Fn<T,T> f) proves(forall(T a){f(a)==f(a)}) { refl; }
law apart(@Type T,T a,T b) expects(d : a==b ==> false) proves(a != b)
{
    assume e : a==b;
    exact d;
}
CPP
"$cppl" -std=c++20 -fsyntax-only bodies.cpp --cppl-emit-evidence=bodies.ev
"$recheck" bodies.ev > bodies.log
grep -Fq '39 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 39 obligations' bodies.log
test "$(grep -c '(cut 0 (assumption 0)' bodies.ev)" = 10
# A body of one closing statement is that statement's claim.
grep -F ':partial ' bodies.ev | { grep -Fvq '(cut 0' && cat > /dev/null; }
test "$(grep -c ':partial ' bodies.ev)" = 1
# Tampered steps keep their length. Each is refused by the reader.
damage() {
    sed "$1" bodies.ev > damaged-body.ev
    reject_artifact bodies.ev damaged-body.ev damaged-body.log
    grep -Fq "$2" damaged-body.log
}
damage '/:both /s/(cut 0 (assumption 0) (lemma 2 /(cut 0 (assumption 0) (lemma 1 /' 'typed Law dependency identity mismatch'
damage '/:symm /s/(cut 0 (assumption 0) (intro 0) (intro 0) (intro 0)/(cut 0 (assumption 0) (intro 0) (intro 0) (intro 1)/' 'malformed proof step'
damage '/:same /s/(cut 0 (assumption 0) (intro 0)/(cut 0 (assumption 1) (intro 0)/' ''

refuse 'instantiated result differs from the requested goal' <<'CPP'
law first(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,T x) expects(forall(T a){P(a)==>Q(a)},P(x)) proves(Q(x));
law bad(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,@Fn<T,@Prop> R,T x)
    expects(forall(T a){P(a)==>Q(a)},P(x)) proves(R(x))
{
    let h : R(x) = first(P,Q,x);
    exact h;
}
CPP
# PROOF-014. A lemma is not manufactured: its own claim must be proven.
refuse 'typed Law is not proven' <<'CPP'
law bad(@Prop A,@Prop B) expects(a : A) proves(B)
{
    let b : B = { }
    exact b;
}
CPP
refuse 'the evidence states another proposition than the goal' <<'CPP'
law bad(@Prop A,@Prop B,@Prop C) expects(a : A,ab : A==>B) proves(C) { exact ab; }
CPP
refuse "the evidence of 'b' states another proposition" <<'CPP'
law bad(@Prop A,@Prop B) expects(a : A) proves(B)
{
    let b : B = a;
    exact b;
}
CPP
# PROOF-016. The conclusion of a fact is not available while its antecedent is unproven.
refuse 'typed Law is not proven' <<'CPP'
law bad(@Prop A,@Prop B) expects(ab : A==>B) proves(B) { exact ab; }
CPP
refuse 'a statement follows the one that closes the goal' <<'CPP'
law bad(@Prop A,@Prop B) expects(a : A,ab : A==>B) proves(B)
{
    exact ab;
    let x : A = a;
}
CPP
# PROOF-010.
refuse 'assume names neither an unnamed premise nor the antecedent of the goal' <<'CPP'
law bad(@Prop A,@Prop B) expects(a : A) proves(A==>B) { assume h : B; }
CPP
refuse "the name 'a' is already bound in this proof" <<'CPP'
law bad(@Prop A,@Prop B) expects(a : A,ab : A==>B) proves(B)
{
    let a : B = ab;
    exact a;
}
CPP
# PROOF-015. A fact of a nested body is not in scope after it.
refuse "'inner' is neither a fact in scope nor an earlier Law" <<'CPP'
law bad(@Prop A,@Prop B) expects(a : A,ab : A==>B) proves(B)
{
    let b : B = {
        let inner : B = ab;
        exact inner;
    }
    exact inner;
}
CPP
# PROOF-015. A fact is not in scope in its own evidence.
refuse "'b' is neither a fact in scope nor an earlier Law" <<'CPP'
law bad(@Prop A,@Prop B) expects(a : A,ab : A==>B) proves(B)
{
    let b : B = b;
    exact b;
}
CPP
refuse 'more arguments than this fact quantifies' <<'CPP'
law bad(@Type T,@Fn<T,@Prop> P,T x) expects(h : forall(T a){P(a)}) proves(P(x)) { exact h(x,x); }
CPP
refuse 'this fact is not universally quantified and takes no arguments' <<'CPP'
law bad(@Type T,@Fn<T,@Prop> P,T x) expects(h : P(x)) proves(P(x)) { exact h(x); }
CPP
refuse "'induction' takes a variable of a chain inductive type or of @N, and 'l' is neither" <<'CPP'
@inductive Light { Stop; Go; }
law bad(Light l) proves(l==l) { induction l; }
CPP
refuse 'refl needs an equality whose sides are definitionally equal' <<'CPP'
law bad(@Type T,T a,T b) expects(h : a==b) proves(a==b) { refl; }
CPP

# SCHEMA-029. In the structural reading two indices of one finite type with
# equal values are one index: as arguments of a function, of a predicate and
# of a dependent call, also when the chain passes through another bound.
cat > indices.cpp <<'CPP'
law applied(@N n,@Fn<@Fin<n>,@N> f,@Fin<n> i,@Fin<n> j) expects(value(i)==value(j)) proves(f(i)==f(j));
law carried(@N n,@Fn<@Fin<n>,@Prop> p,@Fin<n> i,@Fin<n> j) expects(value(i)==value(j),p(i)) proves(p(j));
law chain(@N n,@N m,@Fn<@Fin<n>,@Fin<n>,@N> f,@Fin<n> i,@Fin<m> j,@Fin<n> k,@Fin<n> l)
    expects(value(i)==value(j),value(j)==value(k)) proves(f(i,l)==f(k,l));
law returned(@N n,@Pi(@Fin<n> i){@Fin<n>} g,@Fin<n> i,@Fin<n> j)
    expects(value(i)==value(j)) proves(value(g(i))==value(g(j)));
CPP
"$cppl" -std=c++20 -fsyntax-only indices.cpp --cppl-emit-evidence=indices.ev
"$recheck" indices.ev > indices.log
grep -Fq '4 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 4 obligations' indices.log
test "$(grep -c '(typed_law [0-9]*:schema1 (law 0 ' indices.ev)" = 4
# A changed premise no longer states the recorded goal.
sed 's/(given 0 (eq 0 (value 0 (ref 2)) (value 0 (ref 3))))/(given 0 (eq 0 (value 0 (ref 2)) (value 0 (ref 2))))/' \
    indices.ev > damaged-indices.ev
reject_artifact indices.ev damaged-indices.ev damaged-indices.log
sed 's/(call 1 (ref 2))) (call 1 (ref 3)) (direct 0)/(call 1 (ref 3))) (call 1 (ref 3)) (direct 0)/' \
    indices.ev > damaged-indices.ev
reject_artifact indices.ev damaged-indices.ev damaged-indices.log
# Only the equation of exactly these indices identifies them.
refuse 'typed Law is not proven' <<'CPP'
law bad(@N n,@Fn<@Fin<n>,@N> f,@Fin<n> i,@Fin<n> j,@Fin<n> k) expects(value(i)==value(k)) proves(f(i)==f(j));
CPP
refuse 'typed Law is not proven' <<'CPP'
law bad(@N n,@Fn<@Fin<n>,@N> f,@Fn<@Fin<n>,@N> g,@Fin<n> i,@Fin<n> j) expects(value(i)==value(j)) proves(f(i)==g(j));
CPP
refuse 'compare projected values only' <<'CPP'
law bad(@N n,@Fin<n> i,@Fin<n> j) expects(value(i)==value(j)) proves(i==j);
CPP

# SCHEMA-068. Strict order, literals and toInt may be read structurally or
# as a first-order obligation, also over finite indices; the kernel proves
# whichever reading is chosen.
cat > orders.cpp <<'CPP'
law ltTrans(@N a,@N b,@N c) expects(h : a < b,k : b < c) proves(a < c);
law ltLit(@N a) expects(h : a < @N(3)) proves(a < @N(5));
law ltNe(@N i,@N n) expects(h : i < n) proves(i != n);
law finNe(@N n,@Fin<n> i) proves(value(i) != n);
law toIntLt(@N a,@N b) expects(h : a < b) proves(toInt(a) < toInt(b));
law finLe(@N n,@Fn<@Fin<n>,@N> f,@Fin<n> i) expects(h : f(i) < n) proves(f(i) <= n);
law intLit(@Z a) expects(h : a < @Z(0)) proves(a < @Z(1));
law finLt(@N n,@Fin<n> i,@Fin<n> j) expects(h : value(i) < value(j)) proves(value(i) + @N(1) < n);
CPP
"$cppl" -std=c++20 -fsyntax-only orders.cpp --cppl-emit-evidence=orders.ev
"$recheck" orders.ev > orders.log
grep -Fq '8 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 8 obligations' orders.log
sed 's/(lt 0 (ref 0) (nat_lit 3))/(lt 0 (ref 0) (nat_lit 7))/' orders.ev > damaged-orders.ev
reject_artifact orders.ev damaged-orders.ev damaged-orders.log
sed 's/(named 0 (lt 0 (ref 1) (ref 2)))/(named 0 (lt 0 (ref 2) (ref 1)))/' orders.ev > damaged-orders.ev
reject_artifact orders.ev damaged-orders.ev damaged-orders.log
refuse "law 'bad' is not proven" <<'CPP'
law bad(@N a,@N b,@N c) expects(h : a < b,k : c < b) proves(a < c);
CPP
refuse "law 'bad' is not proven" <<'CPP'
law bad(@N n,@Fin<n> i,@Fin<n> j) expects(h : value(i) < value(j)) proves(value(j) + @N(1) < n);
CPP

# SCHEMA-015, GRAMMAR 3.1. A top-level comma in `expects` separates ordered
# premises, also when no premise is named; never the C++ comma operator.
cat > premises.cpp <<'CPP'
law listed(@N a,@N b,@N c) expects(a < b,b < c) proves(a < c);
law clauses(@Z a,@Z b,@Z c,@Z d) expects(a < b,b < c) expects(c < d) proves(a < d);
law nestedComma(@N a,@N b) expects(a < b,forall(@N j,@N k){ j < k ==> j < k + @N(1) }) proves(a < b + @N(1));
law flags(bool a,bool b) expects(a,b) proves(a && b);
CPP
"$cppl" -std=c++20 -fsyntax-only premises.cpp --cppl-emit-evidence=premises.ev
"$recheck" premises.ev > premises.log
grep -Fq '4 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 4 obligations' premises.log
head -1 premises.cpp > listed.cpp
"$cppl" -std=c++20 -fsyntax-only listed.cpp --cppl-emit-evidence=listed.ev
awk -v from='(prim less 0 s (var 2) (var 1))' -v to='(prim less 0 s (var 1) (var 2))' \
    -f "$support/replace-first.awk" listed.ev > damaged-listed.ev
reject_artifact listed.ev damaged-listed.ev damaged-listed.log
# Dropping either premise leaves a Law that does not hold.
refuse "law 'bad' is not proven" <<'CPP'
law bad(@N a,@N b,@N c) expects(b < c) proves(a < c);
CPP
refuse "law 'bad' is not proven" <<'CPP'
law bad(@N a,@N b,@N c) expects(a < b) proves(a < c);
CPP
refuse "law 'bad' is not proven" <<'CPP'
law bad(@N a,@N b,@N c) expects(a < b,a < c) proves(b < c);
CPP
refuse "law 'bad' is not proven" <<'CPP'
law bad(bool a,bool b) expects(b) proves(a && b);
CPP

# SCHEMA-007. A `bool` parameter splits into its two values.
cat > booleans.cpp <<'CPP'
law cases(@Fn<bool,@Prop> P,bool b) expects(t : P(decide(true)),f : P(decide(false))) proves(P(b));
law image(@Type T,@Fn<bool,T> g,bool b) proves(g(b)==g(decide(true)) || g(b)==g(decide(false)));
law pairs(@Fn<bool,bool,@Prop> P,bool a,bool b)
    expects(tt : P(decide(true),decide(true)),tf : P(decide(true),decide(false)),
            ft : P(decide(false),decide(true)),ff : P(decide(false),decide(false)))
    proves(P(a,b));
CPP
"$cppl" -std=c++20 -fsyntax-only booleans.cpp --cppl-emit-evidence=booleans.ev
"$recheck" booleans.ev > booleans.log
grep -Fq '3 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 3 obligations' booleans.log
test "$(grep -c '(typed_law [0-9]*:schema1 (law 0 .*(cases 0)' booleans.ev)" = 3
# The premise for one combination no longer covers it.
sed 's/(call 0 (decide 0 (top 0)) (decide 0 (bottom 0)))/(call 0 (decide 0 (bottom 0)) (decide 0 (top 0)))/' \
    booleans.ev > damaged-booleans.ev
reject_artifact booleans.ev damaged-booleans.ev damaged-booleans.log
refuse 'typed Law is not proven' <<'CPP'
law bad(@Fn<bool,@Prop> P,bool b) expects(t : P(decide(true))) proves(P(b));
CPP
refuse 'typed Law is not proven' <<'CPP'
law bad(@Fn<bool,bool,@Prop> P,bool a,bool b)
    expects(tt : P(decide(true),decide(true)),tf : P(decide(true),decide(false)),ft : P(decide(false),decide(true)))
    proves(P(a,b));
CPP

# SCHEMA-076. Reads witnessed by the guards of `==>`, `&&`, `||` and a
# choice; under formal_coq_typed_laws the reference replay agrees on them
# (guard_reads_sound in TypedLawReplay.v).
cat > guarded.cpp <<'CPP'
law implied(@Type T,@Seq<T> s,@N i,T x)
    expects(forall(@N j){ j < size(s) ==> at(s,j) == x }) proves(i < size(s) ==> s[i] == x);
law conjoined(@Type T,@Seq<T> s,@N i,T x) expects(i < size(s) && s[i] == x) proves(x == x);
law disjoined(@Type T,@Seq<T> s,@N i,T x)
    expects(forall(@N j){ !(j < size(s)) || at(s,j) == x }) proves(!(i < size(s)) || s[i] == x);
law chosen(@Type T,@Seq<T> s,@N i,T x)
    expects(forall(@N j){ j < size(s) ==> at(s,j) == x }) proves((i < size(s) ? s[i] : x) == x);
CPP
"$cppl" -std=c++20 -fsyntax-only guarded.cpp --cppl-emit-evidence=guarded.ev
"$recheck" guarded.ev > guarded.log
grep -Fq '4 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 4 obligations' guarded.log
head -2 guarded.cpp > implied.cpp
"$cppl" -std=c++20 -fsyntax-only implied.cpp --cppl-emit-evidence=implied.ev
# A witness index beyond the guards in scope.
sed 's/(guard_witness 0)/(guard_witness 1)/' implied.ev > damaged-implied.ev
reject_artifact implied.ev damaged-implied.ev damaged-implied.log

# SCHEMA-068, SCHEMA-012, SCHEMA-029, SCHEMA-027 (reader rules) in the
# differential corpus: a call observed under an existential, calls in a
# quotient Law, congruence at a rigid type and scalar conversions.
cat > observed.cpp <<'CPP'
law natural(@Fn<@N,@N> f,@Fn<@N,@N> g) proves(exists(@N i){f(i) + g(i) == g(i) + f(i)});
law atIndex(@N n,@Fn<@Fin<n>,@N> f,@Fin<n> j) expects(f(j) == @N(7)) proves(exists(@Fin<n> i){f(i) == @N(7)});
@quotient Same(@Z x,@Z y) = x == y;
@lift shifted(Same x) : @Z = x + @Z(1);
law sameCall(Same a,Same b,@Fn<@Z,@Z> f) expects(a == b) proves(f(shifted(a)) == f(shifted(b)));
law twice(@Type T,@Fn<T,T> f,T x) expects(f(x) == x) proves(f(f(x)) == x);
law binary(@Type T,@Fn<T,T,T> g,T x,T y,T z) expects(x == y) proves(g(g(x,z),z) == g(g(y,z),z));
law sum(@N a,@N b) proves(@Z(a + b) == toInt(a) + toInt(b));
law naturalIdentity(@N a,@N b) proves(@N(natDiv(a,b)) == natDiv(a,b));
CPP
"$cppl" -std=c++20 -fsyntax-only observed.cpp --cppl-emit-evidence=observed.ev
"$recheck" observed.ev > observed.log
grep -Fq '11 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 11 obligations' \
    observed.log
