#!/usr/bin/env bash
# SPEC: SCHEMA-027 SCHEMA-032 SCHEMA-007
# `@Z(e)` and `@N(e)` of any natural or integer expression in a typed
# Law are the existing operations, with the certificate of `toInt` or of e.
set -euo pipefail
cppl=$1
recheck=$5
mkdir -p "$3"
cd "$(mktemp -d "$3/conversions.XXXXXXXX")"

written() {
    mkdir -p "$1"
    cat > "$1/law.cpp"
    for std in c++17 c++20 c++23; do
        (cd "$1" && "$cppl" -std=$std -fsyntax-only law.cpp --cppl-emit-evidence=law.$std.ev)
        "$recheck" "$1/law.$std.ev" > "$1/report.$std"
        grep -Fq '6 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 6 obligations,' \
            "$1/report.$std"
    done
    cmp "$1/law.c++17.ev" "$1/law.c++20.ev"
    cmp "$1/law.c++20.ev" "$1/law.c++23.ev"
}

written converted <<'CPP'
law widen(@Type T, @N n) proves (@Z(n) == toInt(n));

law same(@Type T, @Z z, @N n) proves (@Z(z) == z && @N(n) == n);

law read(@Type T, @Seq<@N> s, @N i) expects (h : i < size(s)) proves (@Z(s[i]) == toInt(at(s, i, h)));

law sum(@Type T, @N a, @N b) proves (@Z(a + b) == toInt(a) + toInt(b));

law called(@Type T, @Fn<@N, @N> f, @N a) proves (@Z(f(a)) == toInt(f(a)));

@def twice(@N n) : @Z = @Z(n) + @Z(n);
law defined(@Type T, @N n) proves (twice(n) == toInt(n) + toInt(n) && @Z(natSub(n, n)) == @Z(0));
CPP
written intrinsic <<'CPP'
law widen(@Type T, @N n) proves (toInt(n) == toInt(n));

law same(@Type T, @Z z, @N n) proves (z == z && n == n);

law read(@Type T, @Seq<@N> s, @N i) expects (h : i < size(s)) proves (toInt(at(s, i, h)) == toInt(at(s, i, h)));

law sum(@Type T, @N a, @N b) proves (toInt(a + b) == toInt(a) + toInt(b));

law called(@Type T, @Fn<@N, @N> f, @N a) proves (toInt(f(a)) == toInt(f(a)));

@def twice(@N n) : @Z = toInt(n) + toInt(n);
law defined(@Type T, @N n) proves (twice(n) == toInt(n) + toInt(n) && toInt(natSub(n, n)) == @Z(0));
CPP
# Two spellings, one operation: the certificates are byte for byte equal.
cmp converted/law.c++20.ev intrinsic/law.c++20.ev

refuse() {
    local reason=$1
    cat > bad.cpp
    for std in c++17 c++20 c++23; do
        cp converted/law.c++20.ev stale.ev
        if "$cppl" -std=$std -fsyntax-only bad.cpp --cppl-emit-evidence=stale.ev > error 2>&1 ||
            test -s stale.ev || ! grep -Fq "$reason" error; then
            cat bad.cpp error >&2
            exit 1
        fi
    done
}
neither="converts a value of @N or @Z; the type of this operand is neither (SCHEMA-027)"
refuse "'@Z(e)' $neither" <<'CPP'
law bad(@Type T, T x) proves (@Z(x) == @Z(0));
CPP
refuse "'@N(e)' $neither" <<'CPP'
law bad(@Type T, @Seq<@N> s) proves (@N(s) == @N(0));
CPP
refuse "'@Z(e)' $neither" <<'CPP'
law bad(@Type T, @Prop P) proves (@Z(P) == @Z(0));
CPP
# A partial conversion is never made total: an integer has no typed natural.
refuse "'@N(e)' of an integer, which owes '@Z(0) <= e' (SCHEMA-032), has no typed node" <<'CPP'
law bad(@Type T, @Z z) expects (@Z(0) <= z) proves (@N(z) == @N(z));
CPP
refuse "'@N(e)' of an integer, which owes '@Z(0) <= e' (SCHEMA-032), has no typed node" <<'CPP'
law bad(@Type T, @N n) proves (@N(@Z(n)) == n);
CPP

# SCHEMA-007: `true` and `false` where a `bool` value is expected (an
# argument, an operand of `==` with a `bool`, an arm, a definition body, a
# stored or looked-up element) are the decisions `decide(true)` and
# `decide(false)`, with their certificate; as propositions they stay.
decided() {
    mkdir -p "$1"
    cat > "$1/law.cpp"
    for std in c++17 c++20 c++23; do
        (cd "$1" && "$cppl" -std=$std -fsyntax-only law.cpp --cppl-emit-evidence=law.$std.ev)
        "$recheck" "$1/law.$std.ev" > "$1/report.$std"
        grep -Fq '9 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 9 obligations,' \
            "$1/report.$std"
    done
    cmp "$1/law.c++17.ev" "$1/law.c++20.ev"
    cmp "$1/law.c++20.ev" "$1/law.c++23.ev"
}
decided literal <<'CPP'
law pred(@Type T, @Fn<bool, @Prop> P) expects (P(true)) proves (P(true));

law compared(@Type T, bool x) expects (x == true) proves (true == x);

law called(@Type T, @Fn<bool, bool> f) proves (f(false) == f(false));

@def flip(bool x) : bool = x == true ? false : true;
law defined(@Type T) proves (flip(true) == false && flip(false) == true);

law split(@Type T, @Fn<bool, @Prop> P, bool b) expects (P(true), P(false)) proves (P(b));

law chosen(@Type T, bool x, @N i) proves ((i < @N(1) ? true : x) == (i < @N(1) ? true : x));

law branched(@Type T, bool x, @N i) proves (branch(i < @N(1), h, false, x) == branch(i < @N(1), h, false, x));

law stored(@Type T, @Seq<bool> s, @N i) expects (h : i < size(s)) proves (update(s, i, true)[i] == true);

law member(@Type T, @Set<bool> a, @Map<bool, @N> m, @N v) proves (contains(insert(a, false), false) && contains(put(m, true, v), true));
CPP
decided written <<'CPP'
law pred(@Type T, @Fn<bool, @Prop> P) expects (P(decide(true))) proves (P(decide(true)));

law compared(@Type T, bool x) expects (x == decide(true)) proves (decide(true) == x);

law called(@Type T, @Fn<bool, bool> f) proves (f(decide(false)) == f(decide(false)));

@def flip(bool x) : bool = x == decide(true) ? decide(false) : decide(true);
law defined(@Type T) proves (flip(decide(true)) == decide(false) && flip(decide(false)) == decide(true));

law split(@Type T, @Fn<bool, @Prop> P, bool b) expects (P(decide(true)), P(decide(false))) proves (P(b));

law chosen(@Type T, bool x, @N i) proves ((i < @N(1) ? decide(true) : x) == (i < @N(1) ? decide(true) : x));

law branched(@Type T, bool x, @N i) proves (branch(i < @N(1), h, decide(false), x) == branch(i < @N(1), h, decide(false), x));

law stored(@Type T, @Seq<bool> s, @N i) expects (h : i < size(s)) proves (update(s, i, decide(true))[i] == decide(true));

law member(@Type T, @Set<bool> a, @Map<bool, @N> m, @N v) proves (contains(insert(a, decide(false)), decide(false)) && contains(put(m, decide(true), v), decide(true)));
CPP
cmp literal/law.c++20.ev written/law.c++20.ev
# A `false` arm beside a `bool` read is the value false: pointwise
# evidence with that default proves the equality of two maps.
cat > arms.cpp <<'CPP'
law guardedEq(@Map<@Z,bool> a,@Map<@Z,bool> b)
    expects(forall(@Z i){(contains(a,i) <==> contains(b,i)) &&
             (branch(contains(b,i),p,at(b,i,p),false)==branch(contains(a,i),q,at(a,i,q),false))})
    proves(a==b);
CPP
for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only arms.cpp --cppl-emit-evidence=arms.$std.ev
    "$recheck" arms.$std.ev > arms.$std
    grep -Fq '1 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 1 obligations,' \
        arms.$std
done
# The decision keeps its value: true and false stay apart.
refuse "typed Law is not proven" <<'CPP'
law bad(@Type T, @Fn<bool, @Prop> P) expects (P(true)) proves (P(false));
CPP
refuse "typed Law is not proven" <<'CPP'
law bad(@Type T, bool x) expects (x == true) proves (x == false);
CPP
