#!/usr/bin/env bash
# SPEC: SCHEMA-001 SCHEMA-002 SCHEMA-005 SCHEMA-007 SCHEMA-015 SCHEMA-016
# SCHEMA-018 SCHEMA-021 SCHEMA-023 SCHEMA-026 SCHEMA-027 SCHEMA-029
# SPEC: FORALL-003
set -euo pipefail
cppl=$1
mkdir -p "$3"
cd "$(mktemp -d "$3/math-syntax.XXXXXXXX")"

reject() {
    local reason=$1
    cat > bad.cpp
    if "$cppl" -std=c++20 -c bad.cpp -o bad.o --cppl-emit-evidence=bad.ev > log 2>&1; then
        cat bad.cpp >&2
        exit 1
    fi
    grep -F 'error [' log | grep -F -- "$reason" || { cat log >&2; exit 1; }
    test ! -e bad.o
    test ! -s bad.ev
}

reject "expected an identifier before 'as'" <<'CPP'
law keyword(@Type A,A as) proves(as==as);
CPP
grep -Fq 'bad.cpp:1:23: error [cppl-syntax]' log
reject "expected an identifier before 'proves'" <<'CPP'
law keyword(@Type T,T x) expects(proves : x==x) proves(x==x);
CPP
reject "expected an identifier before 'law'" <<'CPP'
law alias(@Type T,T x,T y) expects(law : x==y) proves(x==y);
CPP
reject "expected an identifier before 'match'" <<'CPP'
@structure S(@Type T) { T match; }
law test(@Type T,@Instance<S<T>> d) proves(true);
CPP
reject "expected an identifier before 'true'" <<'CPP'
@inductive List { Nil; Cons(List); }
law test(List t) proves(match(t){Nil=>true,Cons(true)=>true});
CPP
reject 'ambiguous intrinsic' <<'CPP'
law ambiguous(@Type A,@Fn<A,A> size,A x) proves(size(x)==size(x));
CPP
reject 'cppl-syntax' <<'CPP'
law mismatch(@Level u,@Type<u> T,@Family<@Type> F,F(T) x) proves(x==x);
CPP
reject 'cppl-syntax' <<'CPP'
law binder(@Type T,T x) proves(forall(T x){x==x});
CPP
reject 'cppl-syntax' <<'CPP'
law wrong(@Type A,A a,A b,A c) proves(a==b==c);
CPP
reject 'cppl-syntax' <<'CPP'
law partial(@Type A,@Fn<A,A,A> op,A a) proves(op(a)==op(a));
CPP
reject 'cppl-syntax' <<'CPP'
law product(@Type T,T x) proves(x + x * x == x);
CPP
reject 'kernel-rejection' <<'CPP'
law grouping(@Prop P,@Prop Q) proves((P ==> Q ==> P) ==> ((P ==> Q) ==> P));
CPP
# SCHEMA-034 SCHEMA-035. Concrete operations still owe definedness.
reject 'kernel-rejection' <<'CPP'
law empty(@Seq<@Seq<@Z>> s) proves(size(at(s,size(s)))==size(at(s,size(s))));
CPP
reject 'kernel-rejection' <<'CPP'
law partial(@Z a,@Z b) proves(a % b == a % b);
CPP
reject 'kernel-rejection' <<'CPP'
law grouped(@Z a,@Z b,@Z c) proves(a - b - c == a - (b - c));
CPP
# FORALL-003: one clause writes the canonical arrows or the legacy ones.
reject "'->' in a clause that writes a canonical arrow; write '==>'" <<'CPP'
law imp(@Prop P, @Prop Q) proves((P ==> Q) -> (P ==> Q));
CPP
grep -Fq 'bad.cpp:1:44: error [cppl-syntax]' log
reject "'<->' in a clause that writes a canonical arrow; write '<==>'" <<'CPP'
law same(@Prop P, @Prop Q) expects(P <==> Q, Q <-> P) proves(P ==> Q);
CPP
grep -Fq 'bad.cpp:1:48: error [cppl-syntax]' log
reject "'->' in a clause that writes a canonical arrow; write '==>'" <<'CPP'
@def both(@Prop P) : @Prop = (P ==> P) && (P -> P);
law used(@Prop P) proves(both(P) ==> both(P));
CPP
grep -Fq 'bad.cpp:1:46: error [cppl-syntax]' log
