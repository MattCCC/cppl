#!/usr/bin/env bash
# SPEC: SCHEMA-027 SCHEMA-032
# D9: `@Z(e)` and `@N(e)` of any natural or integer expression in a typed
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
