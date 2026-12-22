#!/usr/bin/env bash
# SPEC: SCHEMA-030 SCHEMA-076
# The member and index notation of a mathematical collection is its
# functional observation: one check, one certificate, refusals by name.
set -euo pipefail
cppl=$1
recheck=$5
mkdir -p "$3"
cd "$(mktemp -d "$3/notation.XXXXXXXX")"

cat > notation.cpp <<'CPP'
law index(@Type T, @Seq<T> s, T x)
    expects (forall (@N i) { branch(i < s.size(), h, s[i], x) == x })
    proves (forall (@N j) { branch(j < size(s), g, at(s, j, g), x) == x });

law nested(@Type T, @Seq<@Seq<T>> m, T x)
    expects (forall (@N i, @N j) { branch(i < m.size(), h, branch(j < m[i].size(), g, m[i][j], x), x) == x })
    proves (forall (@N i, @N j) { branch(i < size(m), h, branch(j < size(at(m, i)), g, m[i, j], x), x) == x });

law computed(@Sigma(@N n){@Sized<@Z,n>} p) proves (snd(p).size() == fst(p));

law members(@Type T, @Set<@Z> a, @Z y) expects (a.contains(y)) proves (contains(a, y));

law lookup(@Type T, @Map<@N, @Z> m, @N k, @Z v)
    expects (branch(m.contains(k), h, m[k], v) == v)
    proves (branch(contains(m, k), g, m.at(k), v) == v);

law premise(@Type T, @Seq<T> s, @N i, T x)
    expects (h : i < size(s), s[i] == x)
    proves (x == at(s, i, h));

law innermost(@Type T, @Seq<T> s, @N i, T x)
    expects (h : i < size(s))
    proves (branch(i < size(s), g, s[i], x) == at(s, i, h));

@structure Box(@Type T) { T size; @Fn<T,T> at; }
law fields(@Type T, @Instance<Box<T>> d, T x) expects (x == d.size) proves (d.at(x) == d.at(d.size));
CPP

for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only notation.cpp --cppl-emit-evidence=notation.$std.ev
    "$recheck" notation.$std.ev > report.$std
    grep -Fq '8 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 8 obligations,' \
        report.$std
done
cmp notation.c++17.ev notation.c++20.ev
cmp notation.c++20.ev notation.c++23.ev

# D5: the certificate of each notation is byte for byte that of the
# functional observation, with the witness inferred or written.
written() {
    mkdir -p "$1"
    cat > "$1/law.cpp"
    (cd "$1" && "$cppl" -std=c++20 -fsyntax-only law.cpp --cppl-emit-evidence=law.ev)
    "$recheck" "$1/law.ev" > "$1/report"
    grep -Fq '1 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 1 obligations,' \
        "$1/report"
}
same() {
    local first=$1
    shift
    written "$first"
    for other in "$@"; do
        cmp "$first/law.ev" "$other/law.ev"
    done
}
written functional <<'CPP'
law read(@Type T, @Seq<@Seq<T>> m, @N i, @N j, T x) expects (h : i < size(m), g : j < size(at(m, i)), at(at(m, i), j) == x) proves (x == at(at(m, i), j));
CPP
written explicit <<'CPP'
law read(@Type T, @Seq<@Seq<T>> m, @N i, @N j, T x) expects (h : i < size(m), g : j < size(at(m, i, h)), at(at(m, i, h), j, g) == x) proves (x == at(at(m, i, h), j, g));
CPP
same postfix functional explicit <<'CPP'
law read(@Type T, @Seq<@Seq<T>> m, @N i, @N j, T x) expects (h : i < m.size(), g : j < m[i].size(), m[i][j] == x) proves (x == m[i, j]);
CPP
written maps <<'CPP'
law key(@Type T, @Map<@N, @Z> m, @Set<@N> a, @N k, @Z v) expects (h : contains(m, k), at(m, k) == v, contains(a, k)) proves (at(m, k, h) == v);
CPP
same members maps <<'CPP'
law key(@Type T, @Map<@N, @Z> m, @Set<@N> a, @N k, @Z v) expects (h : m.contains(k), m[k] == v, a.contains(k)) proves (m.at(k) == v);
CPP

refuse() {
    local reason=$1
    cat > bad.cpp
    for std in c++17 c++20 c++23; do
        cp notation.c++20.ev stale.ev
        if "$cppl" -std=$std -fsyntax-only bad.cpp --cppl-emit-evidence=stale.ev > error 2>&1 ||
            test -s stale.ev || ! grep -Fq "$reason" error; then
            cat bad.cpp error >&2
            exit 1
        fi
    done
}
unknown="of a mathematical collection; a collection has size(), contains(x), at(i) and [i] (SCHEMA-076)"
refuse "unknown member 'length' $unknown" <<'CPP'
law bad(@Type T, @Seq<T> s) proves (s.length() == s.length());
CPP
refuse "unknown member 'front' $unknown" <<'CPP'
law bad(@Type T, @Seq<@Seq<T>> m, T x) proves (m[@N(0)].front() == x);
CPP
refuse "the collection member 'at' is a function; write '.at(x)'" <<'CPP'
law bad(@Type T, @Seq<@Seq<T>> m) proves (m[@N(0)].at.size() == @N(0));
CPP
refuse "the collection member 'size' is a function; write '.size()'" <<'CPP'
law bad(@Type T, @Seq<T> s) proves (s.size == size(s));
CPP
refuse "the collection member 'size' takes no argument" <<'CPP'
law bad(@Type T, @Seq<T> s, @N n) proves (s.size(n) == n);
CPP
refuse "the collection member 'contains' takes one argument" <<'CPP'
law bad(@Type T, @Set<@Z> a) proves (a.contains());
CPP
needs="this read needs a proof of 'i < size(s)' (of 'contains(m, k)' for a map) in scope"
# The second arm of a case proves the negation of its condition.
refuse "$needs" <<'CPP'
law bad(@Type T, @Seq<T> s, @N i, T x) proves (branch(i < size(s), h, x, s[i]) == x);
CPP
# A witness of another index, another sequence or another map key is none.
refuse "$needs" <<'CPP'
law bad(@Type T, @Seq<T> s, @N i, @N j, T x) proves (branch(j < size(s), h, s[i], x) == x);
CPP
refuse "$needs" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, @N i, T x) expects (h : i < size(t)) proves (s[i] == x);
CPP
refuse "$needs" <<'CPP'
law bad(@Type T, @Map<@N, @Z> m, @N k, @N j, @Z v) expects (h : contains(m, j)) proves (m[k] == v);
CPP
# An unnamed premise is no witness, and neither is a guard that does not
# enclose the read: an antecedent read, an equivalence, the first arm's
# guard in the second arm, a plain `||` and a negated guard.
refuse "$needs" <<'CPP'
law bad(@Type T, @Seq<T> s, @N i, T x) expects (i < size(s)) proves (s.at(i) == x);
CPP
refuse "$needs" <<'CPP'
law bad(@Type T, @Seq<T> s, @N i, T x) proves (s[i] == x ==> i < size(s));
CPP
refuse "$needs" <<'CPP'
law bad(@Type T, @Seq<T> s, @N i, T x) proves (i < size(s) <==> s[i] == x);
CPP
refuse "$needs" <<'CPP'
law bad(@Type T, @Seq<T> s, @N i, T x) proves ((i < size(s) ? x : s[i]) == x);
CPP
refuse "$needs" <<'CPP'
law bad(@Type T, @Seq<T> s, @N i, T x) proves (i < size(s) || s[i] == x);
CPP
refuse "$needs" <<'CPP'
law bad(@Type T, @Seq<T> s, @N i, T x) proves (!(i < size(s)) ==> s[i] == x);
CPP
refuse "$needs" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, @N i, T x) proves (i < size(t) ==> s[i] == x);
CPP
refuse "$needs" <<'CPP'
law bad(@Type T, @Seq<T> s, @N i, T x) proves ((i < size(s) ==> x == x) && s[i] == x);
CPP

# SCHEMA-076: the guards of short-circuit evaluation witness a read, with
# the same certificate as the case or premise that states the same bound.
cat > guards.cpp <<'CPP'
law implied(@Type T, @Seq<T> s, @N i, T x)
    expects (forall (@N j) { j < size(s) ==> at(s, j) == x })
    proves (i < size(s) ==> s[i] == x);

law conjoined(@Type T, @Seq<T> s, @N i, T x) expects (i < size(s) && s[i] == x) proves (x == x);

law disjoined(@Type T, @Seq<T> s, @N i, T x)
    expects (forall (@N j) { !(j < size(s)) || at(s, j) == x })
    proves (!(i < size(s)) || s[i] == x);

law chosen(@Type T, @Seq<T> s, @N i, T x)
    expects (forall (@N j) { j < size(s) ==> at(s, j) == x })
    proves ((i < size(s) ? s[i] : x) == x);

law negated(@Type T, @Seq<T> s, @N i, T x)
    proves ((!(i < size(s)) ? x : s.at(i)) == (!(i < size(s)) ? x : s.at(i)));

law keyed(@Type T, @Map<@N, @Z> m, @N k, @Z v)
    expects (forall (@N j) { m.contains(j) ==> m[j] == v })
    proves (contains(m, k) ==> m[k] == v);

law nested(@Type T, @Seq<@Seq<T>> m, @N i, @N j, T x)
    expects (forall (@N a, @N b) { a < size(m) && b < size(m[a]) ==> m[a][b] == x })
    proves (i < m.size() ==> (j < m[i].size() ==> m[i, j] == x));

law found(@Type T, @Seq<T> s, @N i, T x)
    expects (h : i < size(s), s[i] == x)
    proves (exists (@N j) { j < size(s) && s[j] == x });

@def readOrZero(@Seq<@Z> s, @N i) : @Z = i < size(s) ? s[i] : @Z(0);
law defined(@Seq<@Z> s, @N i) proves (readOrZero(s, i) == branch(i < size(s), p, at(s, i, p), @Z(0)));
CPP
for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only guards.cpp --cppl-emit-evidence=guards.$std.ev
    "$recheck" guards.$std.ev > guards.$std
    grep -Fq '9 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 9 obligations,' \
        guards.$std
done
cmp guards.c++17.ev guards.c++20.ev
cmp guards.c++20.ev guards.c++23.ev
written guarded <<'CPP'
law read(@Type T, @Seq<T> s, @N i, T x) expects (h : i < size(s), s[i] == x) proves (i < size(s) ==> s[i] == x);
CPP
grep -Fq '(witness 0)' guarded/law.ev
if grep -Fq 'guard_witness' guarded/law.ev; then
    echo 'a named premise yields to a guard' >&2
    exit 1
fi

# The reader resolves a guard witness itself: another guard, or none, is
# refused even when the certificate is otherwise intact.
tamper() {
    local name=$1 reason=$2
    shift 2
    sed "$@" guards.c++20.ev > $name.ev
    # The edit keeps every length, so the framing still reads and the
    # one refusal is the witness check itself.
    if cmp -s guards.c++20.ev $name.ev || test "$(wc -c < guards.c++20.ev)" != "$(wc -c < $name.ev)" ||
        "$recheck" $name.ev > $name.log 2>&1 || ! grep -Fxq "cppl-recheck: rejected: $reason" $name.log; then
        cat $name.log >&2
        exit 1
    fi
}
tamper outer-guard 'missing or mismatched index proof' -e '/(guard_witness 1)/s/(guard_witness 1)/(guard_witness 0)/'
tamper no-guard 'missing lexical witness' -e 's/(guard_witness 0)/(guard_witness 5)/'
# Notation observes only the domain the observation has.
refuse "expected sequence" <<'CPP'
law bad(@Type T, @N n) proves (n.size() == n);
CPP
refuse "expected sequence" <<'CPP'
law bad(@Type T, @Set<@Z> a, @Z y, @Z v) proves (branch(a.contains(y), h, a[y], v) == v);
CPP
