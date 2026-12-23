#!/usr/bin/env bash
# SPEC: SCHEMA-010 SCHEMA-026 SCHEMA-029 SCHEMA-030 SCHEMA-031
# Domains of mathematical Laws: finite indices identified by their values
# and subtypes over every ordinary carrier, from source to independent replay.
set -euo pipefail
cppl=$1
recheck=$5
support=$(cd "$(dirname "$0")/../support" && pwd)
mkdir -p "$3"
cd "$(mktemp -d "$3/domains.XXXXXXXX")"

accept() {
    local name=$1 count=$2
    cat > "$name.cpp"
    "$cppl" -std=c++20 -fsyntax-only "$name.cpp" --cppl-emit-evidence="$name.ev" \
        --cppl-emit-projection="$name.ii"
    "$recheck" "$name.ev" > "$name.log"
    grep -Fq "$count proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $count obligations," "$name.log"
    if grep -Eq '@Fin|@Subtype|value\(' "$name.ii"; then exit 1; fi
}

refuse() {
    local name=$1 reason=$2
    cat > "$name.cpp"
    if "$cppl" -std=c++20 -fsyntax-only "$name.cpp" --cppl-emit-evidence="$name.ev" > "$name.out" 2> "$name.err"; then
        exit 1
    fi
    grep -Fq "$reason" "$name.err"
    test ! -s "$name.ev"
}

# SCHEMA-029. Equal values identify finite indices of one type, as
# arguments of a function inside arithmetic, through a returned index
# and along a chain of equations.
accept finite 5 <<'CPP'
law sameValue(@N n,@Fn<@Fin<n>,@N> f,@Fin<n> i,@Fin<n> j)
    expects(value(i)==value(j)) proves(f(i)+@N(1)==f(j)+@N(1));
law secondFixed(@N n,@Fn<@Fin<n>,@Fin<n>,@N> f,@Fin<n> i,@Fin<n> j,@Fin<n> k)
    expects(value(i)==value(j)) proves(f(i,k)+@N(1)==f(j,k)+@N(1));
law returned(@N n,@Fn<@Fin<n>,@Fin<n>> g,@Fn<@Fin<n>,@N> f,@Fin<n> i,@Fin<n> j)
    expects(value(g(i))==value(j)) proves(f(g(i))+@N(1)==f(j)+@N(1));
law chained(@N n,@Fn<@Fin<n>,@Z> f,@Fin<n> i,@Fin<n> j,@Fin<n> k)
    expects(value(i)==value(j),value(j)==value(k)) proves(f(i)-f(k)==@Z(0));
law reused(@N m,@Fn<@Fin<m>,@N> g,@Fin<m> a,@Fin<m> b)
    expects(value(a)==value(b)) proves(g(a)+@N(1)==g(b)+@N(1))
{ exact sameValue(m,g,a,b); }
CPP
grep -Fq '(forall_elim ' finite.ev

# Equality of results needs equal values, not an order or a bound.
refuse unrelated kernel-rejection <<'CPP'
law unrelated(@N n,@Fn<@Fin<n>,@N> f,@Fin<n> i,@Fin<n> j) proves(f(i)+@N(1)==f(j)+@N(1));
CPP
refuse ordered kernel-rejection <<'CPP'
law ordered(@N n,@Fn<@Fin<n>,@N> f,@Fin<n> i,@Fin<n> j)
    expects(value(i)<=value(j)) proves(f(i)+@N(1)==f(j)+@N(1));
CPP
refuse otherFunction kernel-rejection <<'CPP'
law otherFunction(@N n,@Fn<@Fin<n>,@N> f,@Fn<@Fin<n>,@N> g,@Fin<n> i,@Fin<n> j)
    expects(value(i)==value(j)) proves(f(i)+@N(1)==g(j)+@N(1));
CPP
refuse argumentOnly kernel-rejection <<'CPP'
law argumentOnly(@N n,@Fn<@Fin<n>,@Fin<n>> g,@Fn<@Fin<n>,@N> f,@Fin<n> i,@Fin<n> j)
    expects(value(i)==value(j)) proves(f(g(i))+@N(1)==f(j)+@N(1));
CPP
# SCHEMA-029. Indices remain incomparable except through value.
refuse direct 'compare projected values only' <<'CPP'
law direct(@N n,@Fin<n> i,@Fin<n> j) expects(value(i)==value(j)) proves(i==j);
CPP

# An altered premise in the certificate no longer matches the proof.
awk -v from='(eq 0 (value 0 (ref 2)) (value 0 (ref 3)))' -v to='(le 0 (value 0 (ref 2)) (value 0 (ref 3)))' \
    -f "$support/replace-first.awk" finite.ev > altered.ev
! cmp -s finite.ev altered.ev || exit 1
status=0
"$recheck" altered.ev > altered.log 2>&1 || status=$?
test "$status" = 1
if grep -Fq '5 proven assumption-free' altered.log; then exit 1; fi

# SCHEMA-010, SCHEMA-031. A subtype restricts any ordinary carrier or a
# rigid type. Its value keeps the predicate, including inside a
# dictionary, a finite index, a collection and an exact application.
accept subtypes 9 <<'CPP'
@structure Monoid(@Type T){@Fn<T,T,T> op; T e;}
law kept(@Type T,@Fn<T,@Prop> p,@Subtype(T a){p(a)} x) proves(p(value(x)));
law weaker(@Type T,@Fn<T,@Prop> p,@Fn<T,@Prop> q,@Subtype(T a){p(a)} x)
    expects(forall(T a){p(a)==>q(a)}) proves(q(value(x)));
law reuse(@Type S,@Fn<S,@Prop> r,@Subtype(S b){r(b)} y) proves(r(value(y)))
{ exact kept; }
law congruent(@Type T,@Fn<T,T> f,@Fn<T,@Prop> p,@Subtype(T a){p(a)} x,@Subtype(T a){p(a)} y)
    expects(value(x)==value(y)) proves(f(value(x))==f(value(y)));
law neutral(@Type T,@Instance<Monoid<T>> m,@Subtype(T a){m.op(m.e,a)==a} x)
    proves(m.op(m.e,value(x))==value(x));
law positiveIndex(@N n,@Subtype(@Fin<n> a){@N(0)<value(a)} x) proves(@N(1)<n);
law nonempty(@Subtype(@Seq<@Z> s){@N(0)<size(s)} x) proves(@N(1)<=size(value(x)));
law keyed(@Subtype(@Map<@N,@Z> m){contains(m,@N(0))} x) proves(contains(value(x),@N(0)));
law scalar(@Subtype(@N a){@N(0)<a} x) proves(@N(1)<=value(x));
CPP
grep -Fq '(forall_elim 0 (d' subtypes.ev

# The predicate is the only fact about a value. Carriers stay ordinary.
refuse other kernel-rejection <<'CPP'
law other(@Type T,@Fn<T,@Prop> p,@Fn<T,@Prop> q,@Subtype(T a){p(a)} x) proves(q(value(x)));
CPP
refuse propositions 'expected an ordinary subtype carrier' <<'CPP'
law propositions(@Subtype(@Prop a){a} x) proves(true);
CPP
refuse forward 'unknown typed Law binder' <<'CPP'
law forward(@Type T,@Subtype(T a){p(a)} x,@Fn<T,@Prop> p) proves(true);
CPP
refuse wrongCarrier 'different type' <<'CPP'
law wrongCarrier(@Type T,@Type U,@Fn<U,@Prop> p,@Subtype(T a){p(a)} x) proves(true);
CPP
refuse sameSubtype 'compare projected values only' <<'CPP'
law sameSubtype(@Type T,@Fn<T,@Prop> p,@Subtype(T a){p(a)} x,@Subtype(T a){p(a)} y)
    expects(value(x)==value(y)) proves(x==y);
CPP

# Replay checks the predicate again at a changed carrier of equal length.
awk -v from='(subtype 0 (rigid 0)' -v to='(subtype 0 (boolean)' -f "$support/replace-first.awk" subtypes.ev > carrier.ev
! cmp -s subtypes.ev carrier.ev || exit 1
status=0
"$recheck" carrier.ev > carrier.log 2>&1 || status=$?
test "$status" = 1
if grep -Fq '9 proven assumption-free' carrier.log; then exit 1; fi
