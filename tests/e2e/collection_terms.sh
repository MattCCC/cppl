#!/usr/bin/env bash
# SPEC: COLLTERM-001 COLLTERM-004 COLLTERM-005 COLLTERM-006 COLLTERM-007
# SPEC: COLLTERM-008 COLLTERM-009 COLLTERM-010 COLLTERM-012
# SPEC: COLLECTION-004 SCHEMA-067 SCHEMA-074 SCHEMA-077 SCHEMA-091
# A Law and a fact about every collection are applied at a construction. The
# certificate holds the collection term that the construction denotes, the
# reader computes what the Law or the fact observes of it, and the result is
# the goal that the client wrote. No name of a construction reaches the
# certificate.
set -euo pipefail
cppl=$1
recheck=$5
root=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$3"
cd "$(mktemp -d "$3/terms.XXXXXXXX")"

# proven NAME COUNT: NAME.cpp is proven in each standard, assumption-free in
# each of its COUNT obligations, always with the same certificate, and that
# certificate names no operation on a collection.
proven() {
    local name=$1 count=$2 std
    for std in c++17 c++20 c++23 c++26; do
        "$cppl" -std=$std -fsyntax-only $name.cpp --cppl-emit-evidence=$name.$std.ev
        "$recheck" $name.$std.ev > $name.$std
        grep -Fq "$count proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $count obligations," \
            $name.$std
    done
    cmp $name.c++17.ev $name.c++20.ev
    cmp $name.c++20.ev $name.c++23.ev
    cmp $name.c++23.ev $name.c++26.ev
    if grep -Eq '\((concat|update|reverse|transform|insert|erase|set_union|set_intersection|set_difference|filter|put|keys|@Seq|@Set|@Map|\{\})[ )]' \
        $name.c++20.ev; then
        echo "the certificate of $name names an operation on a collection" >&2
        exit 1
    fi
}

# An earlier Law at a construction: its premises and its conclusion are read
# at the term. A size is the sum of the lengths, a read is lifted into the
# cases of the segments, and membership is the predicate or the domain at the
# element.
cat > applied.cpp <<'CPP'
law found(@Type T, @Seq<T> s, @N i, T x)
    expects (h : i < size(s), g : s[i] == x)
    proves (contains(s, x));

law found_image(@Type T, @Type U, @Seq<T> s, @Fn<T, U> f, @N i, U y)
    expects (h : i < size(s), g : transform(s, f)[i] == y)
    proves (contains(transform(s, f), y))
{
    exact found(U, transform(s, f), i, y);
}

law found_joined(@Type T, @Seq<T> s, @Seq<T> t, @N i, T x)
    expects (h : i < size(concat(s, t)), g : concat(s, t)[i] == x)
    proves (contains(concat(s, t), x))
{
    exact found(T, concat(s, t), i, x);
}

law found_nested(@Type T, @Seq<T> s, @Seq<T> t, @Seq<T> u, @N i, T x)
    expects (h : i < size(concat(s, concat(t, u))), g : concat(s, concat(t, u))[i] == x)
    proves (contains(concat(s, concat(t, u)), x))
{
    exact found(T, concat(s, concat(t, u)), i, x);
}

law shared(@Set<@Z> a, @Set<@Z> b, @Z x)
    expects (h : contains(a, x), g : contains(b, x))
    proves (contains(set_intersection(a, b), x));

law shared_union(@Set<@Z> a, @Set<@Z> b, @Set<@Z> c, @Z x)
    expects (h : contains(set_union(a, b), x), g : contains(c, x))
    proves (contains(set_intersection(set_union(a, b), c), x))
{
    exact shared(set_union(a, b), c, x);
}

law shared_inserted(@Set<@Z> a, @Set<@Z> c, @Z x, @Z y)
    expects (h : contains(insert(a, y), x), g : contains(c, x))
    proves (contains(set_intersection(insert(a, y), c), x))
{
    exact shared(insert(a, y), c, x);
}

law shared_erased(@Set<@Z> a, @Set<@Z> c, @Z x, @Z y)
    expects (h : contains(erase(a, y), x), g : contains(c, x))
    proves (contains(set_intersection(erase(a, y), c), x))
{
    exact shared(erase(a, y), c, x);
}

law shared_difference(@Set<@Z> a, @Set<@Z> b, @Set<@Z> c, @Z x)
    expects (h : contains(set_difference(a, b), x), g : contains(c, x))
    proves (contains(set_intersection(set_difference(a, b), c), x))
{
    exact shared(set_difference(a, b), c, x);
}

law shared_filtered(@Set<@Z> a, @Set<@Z> c, @Fn<@Z, bool> p, @Z x)
    expects (h : contains(filter(a, p), x), g : contains(c, x))
    proves (contains(set_intersection(filter(a, p), c), x))
{
    exact shared(filter(a, p), c, x);
}

law shared_keys(@Map<@Z, @N> m, @Set<@Z> c, @Z x)
    expects (h : contains(keys(m), x), g : contains(c, x))
    proves (contains(set_intersection(keys(m), c), x))
{
    exact shared(keys(m), c, x);
}

law shared_literal(@Set<@Z> c, @Z a, @Z b, @Z x)
    expects (h : contains(@Set<@Z>{a, b}, x), g : contains(c, x))
    proves (contains(set_intersection(@Set<@Z>{a, b}, c), x))
{
    exact shared(@Set<@Z>{a, b}, c, x);
}

law kept(@Map<@N, @Z> m, @N j) expects (h : contains(m, j)) proves (contains(keys(m), j));

law kept_put(@Map<@N, @Z> m, @N k, @Z v, @N j)
    expects (h : contains(put(m, k, v), j))
    proves (contains(keys(put(m, k, v)), j))
{
    exact kept(put(m, k, v), j);
}

law kept_erased(@Map<@N, @Z> m, @N k, @N j)
    expects (h : contains(erase(m, k), j))
    proves (contains(keys(erase(m, k)), j))
{
    exact kept(erase(m, k), j);
}

law counted(@Type T, @Seq<T> s, @N n) expects (h : size(s) == n) proves (n == size(s));

law counted_reversed(@Type T, @Seq<T> s, @N n)
    expects (h : size(reverse(s)) == n)
    proves (n == size(reverse(s)))
{
    exact counted(T, reverse(s), n);
}

law counted_updated(@Type T, @Seq<T> s, @N i, T v, @N n)
    expects (h : size(update(s, i, v)) == n)
    proves (n == size(update(s, i, v)))
{
    exact counted(T, update(s, i, v), n);
}
CPP
proven applied 18
for term in sequence_of set_of map_of; do
    grep -Fq "($term " applied.c++20.ev
done

# An abstract Law at an operation on collections. The premise about the
# operation is owed at its terms, where `concat(a, {})` is `a` by its form and
# the equality of two unions is extensional.
cat > algebra.cpp <<'CPP'
law absorbed(@Type A, @Fn<A, A, A> op, A e, A x, @Fn<A, @N> f)
    expects (r : forall(A a){ op(a, e) == a })
    proves (f(op(op(x, e), e)) == f(x));

law joined_with_nothing(@Type T, @Seq<T> s, @Fn<@Seq<T>, @N> f)
    proves (f(concat(concat(s, {}), {})) == f(s))
{
    exact absorbed(@Seq<T>, lambda(@Seq<T> a, @Seq<T> b){ concat(a, b) }, @Seq<T>{}, s, f);
}

law crossed(@Type A, @Fn<A, A, A> op, A x, A y, @Fn<A, @N> f)
    expects (c : forall(A a, A b){ op(a, b) == op(b, a) })
    proves (f(op(x, y)) == f(op(y, x)));

law united(@Set<@Z> a, @Set<@Z> b, @Fn<@Set<@Z>, @N> f)
    proves (f(set_union(a, b)) == f(set_union(b, a)))
{
    exact crossed(@Set<@Z>, lambda(@Set<@Z> p, @Set<@Z> q){ set_union(p, q) }, a, b, f);
}
CPP
proven algebra 4

# Two ways to write one sequence have one normal form, so they are equal as
# arguments of an unknown function.
cat > normal.cpp <<'CPP'
law right_unit(@Type T, @Seq<T> s, @Fn<@Seq<T>, @N> f) proves (f(concat(s, {})) == f(s));

law left_unit(@Type T, @Seq<T> s, @Fn<@Seq<T>, @N> f) proves (f(concat({}, s)) == f(s));

law distributed(@Type T, @Type U, @Seq<T> s, @Seq<T> t, @Fn<T, U> g, @Fn<@Seq<U>, @N> f)
    proves (f(transform(concat(s, t), g)) == f(concat(transform(s, g), transform(t, g))));

@def doubled(@Type T, @Seq<T> s) : @Seq<T> = concat(s, s);

law unfolded(@Type T, @Seq<T> s, @Seq<T> t, @Fn<@Seq<T>, @N> f)
    proves (f(doubled(T, concat(s, t))) == f(concat(concat(s, t), concat(s, t))));
CPP
proven normal 4

# A fact about every collection at a construction: closing a goal, through a
# binding, behind an antecedent that is owed, as an equation of numbers, from
# an earlier Law, and with an observation that computes at the term.
cat > facts.cpp <<'CPP'
law joined(@Type T, @Fn<@Seq<T>, @Prop> p, @Seq<T> s, @Seq<T> t)
    expects (h : forall(@Seq<T> x){ p(x) })
    proves (p(concat(s, t)))
{
    exact h(concat(s, t));
}

law reversed(@Type T, @Fn<@Seq<T>, @Prop> p, @Seq<T> s)
    expects (h : forall(@Seq<T> x){ p(x) })
    proves (p(reverse(s)))
{
    exact h(reverse(s));
}

law updated(@Type T, @Fn<@Seq<T>, @Prop> p, @Seq<T> s, @N i, T v)
    expects (h : forall(@Seq<T> x){ p(x) })
    proves (p(update(s, i, v)))
{
    exact h(update(s, i, v));
}

law stored(@Fn<@Map<@N, @Z>, @Prop> p, @Map<@N, @Z> m, @N k, @Z v)
    expects (h : forall(@Map<@N, @Z> x){ p(x) })
    proves (p(put(m, k, v)))
{
    exact h(put(m, k, v));
}

law named(@Type T, @Fn<@Seq<T>, @Prop> p, @Seq<T> s, @Seq<T> t)
    expects (h : forall(@Seq<T> x){ p(x) })
    proves (p(concat(s, t)))
{
    let k = h(concat(s, t));
    exact k;
}

law owed(@Type T, @Fn<@Seq<T>, @Prop> p, @Fn<@Seq<T>, @Prop> q, @Seq<T> s, @Seq<T> t)
    expects (h : forall(@Seq<T> x){ q(x) ==> p(x) }, g : q(concat(s, t)))
    proves (p(concat(s, t)))
{
    exact h(concat(s, t));
}

law equated(@Type T, @Fn<@Seq<T>, @N> f, @Fn<@Seq<T>, @N> g, @Seq<T> s, @Seq<T> t)
    expects (h : forall(@Seq<T> x){ f(x) == g(x) })
    proves (f(concat(s, t)) == g(concat(s, t)))
{
    exact h(concat(s, t));
}

law same_value(@Type A, A x, @Fn<A, @N> f) proves (f(x) == f(x));

law from_law(@Type T, @Seq<T> s, @Seq<T> t, @Fn<@Seq<T>, @N> f)
    proves (f(concat(s, t)) == f(concat(s, t)))
{
    let k = same_value(@Seq<T>, concat(s, t), f);
    exact k;
}

law measured(@Type T, @Fn<@Seq<T>, @N> f, @Seq<T> s, @Seq<T> t)
    expects (h : forall(@Seq<T> x){ f(x) == size(x) })
    proves (f(concat(s, t)) == size(s) + size(t))
{
    exact h(concat(s, t));
}
CPP
proven facts 16

# A Law of the library at a construction owes nothing that the library has
# not proven: the client adds one obligation to those of the header.
cat > header.cpp <<'CPP'
#include <cppl/sequence_algebra.hpp>
CPP
cat > library.cpp <<'CPP'
#include <cppl/sequence_algebra.hpp>

law image_reversed_twice(@Type A, @Type B, @Seq<A> s, @Fn<A, B> f)
    proves (reverse(reverse(transform(s, f))) == transform(s, f))
{
    exact reverse_involutive(B, transform(s, f));
}
CPP
for name in header library; do
    "$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" $name.cpp --cppl-emit-evidence=$name.ev \
        --cppl-trust-report > $name.report
    grep -Eq '^Laws trusted: +0$' $name.report
    "$recheck" $name.ev > $name.log
done
header=$(grep -Eo '^Laws proven: +[0-9]+' header.report | grep -Eo '[0-9]+$')
library=$(grep -Eo '^Laws proven: +[0-9]+' library.report | grep -Eo '[0-9]+$')
[[ $library -eq $((header + 1)) ]]
grep -Fq "$library proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected" library.log

refuse() {
    local reason=$1 std
    cat > bad.cpp
    for std in c++17 c++20 c++23 c++26; do
        cp applied.c++20.ev stale.ev
        if "$cppl" -std=$std -fsyntax-only bad.cpp --cppl-emit-evidence=stale.ev > error 2>&1 ||
            test -s stale.ev || ! grep -Fq "$reason" error; then
            cat bad.cpp error >&2
            exit 1
        fi
    done
}
# The instance must have exactly the requested operands in order.
refuse "instantiated result differs from the requested goal" <<'CPP'
law found(@Type T, @Seq<T> s, @N i, T x) expects (h : i < size(s), g : s[i] == x) proves (contains(s, x));

law bad(@Type T, @Seq<T> s, @Seq<T> t, @N i, T x)
    expects (h : i < size(concat(s, t)), g : concat(s, t)[i] == x)
    proves (contains(concat(s, t), x))
{
    exact found(T, concat(t, s), i, x);
}
CPP
# The original left-nested regression. Association changes neither the
# certificate nor the required premises. Preserve the path for provenance.
cat > nested.cpp <<'CPP'
law found(@Type T, @Seq<T> s, @N i, T x) expects (h : i < size(s), g : s[i] == x) proves (contains(s, x));

law bad(@Type T, @Seq<T> s, @Seq<T> t, @Seq<T> u, @N i, T x)
    expects (h : i < size(concat(concat(s, t), u)), g : concat(concat(s, t), u)[i] == x)
    proves (contains(concat(concat(s, t), u), x))
{
    exact found(T, concat(concat(s, t), u), i, x);
}
CPP
proven nested 2
cp nested.c++20.ev left.ev
sed 's/concat(concat(s, t), u)/concat(s, concat(t, u))/g' nested.cpp > right.cpp
sed 's/exact found(T, concat(concat(s, t), u)/exact found(T, concat(concat(s, u), t)/' nested.cpp > reordered.cpp
refuse "instantiated result differs from the requested goal" < reordered.cpp
cp right.cpp nested.cpp
proven nested 2
cmp left.ev nested.c++20.ev

# Either the size as written or the size of the normalized term witnesses
# an observed read. A different length or a different index never does.
cat > bounds.cpp <<'CPP'
law source_bound(@Type T, @Seq<T> s, @Seq<T> t, @Seq<T> u, @N i)
    expects (h : i < (size(s) + size(t)) + size(u))
    proves (at(concat(concat(s, t), u), i, h) == concat(concat(s, t), u)[i]);

law measured(@Type T, @Fn<@Seq<T>, @N> f, @Seq<T> s, @Seq<T> t, @Seq<T> u, @Seq<T> v)
    expects (h : forall(@Seq<T> x){ f(x) == size(x) })
    proves (f(concat(s, concat(t, concat(u, v)))) == size(concat(concat(s, t), concat(u, v))))
{
    exact h(concat(concat(concat(s, t), u), v));
}
CPP
proven bounds 2
sed 's/+ size(u))/+ size(s))/' bounds.cpp | refuse "missing or mismatched proof of the bound"
sed 's/h : i </h : @N(0) </' bounds.cpp | refuse "missing or mismatched proof of the bound"

# An update still has two cases and a literal states reads by position.
refuse "instantiated result differs from the requested goal" <<'CPP'
law found(@Type T, @Seq<T> s, @N i, T x) expects (h : i < size(s), g : s[i] == x) proves (contains(s, x));

law bad(@Type T, @Seq<T> s, @N k, T v, @N i, T x)
    expects (h : i < size(update(s, k, v)), g : update(s, k, v)[i] == x)
    proves (contains(update(s, k, v), x))
{
    exact found(T, update(s, k, v), i, x);
}
CPP
refuse "instantiated result differs from the requested goal" <<'CPP'
law found(@Type T, @Seq<T> s, @N i, T x) expects (h : i < size(s), g : s[i] == x) proves (contains(s, x));

law bad(@Type T, T a) proves (contains(@Seq<T>{a}, a))
{
    exact found(T, @Seq<T>{a}, @N(0), a);
}
CPP
# The premises of the Law are owed at the term.
refuse "is not proven" <<'CPP'
law found(@Type T, @Seq<T> s, @N i, T x) expects (h : i < size(s), g : s[i] == x) proves (contains(s, x));

law bad(@Type T, @Seq<T> s, @Seq<T> t, @N i, T x)
    expects (h : i < size(concat(s, t)))
    proves (contains(concat(s, t), x))
{
    exact found(T, concat(s, t), i, x);
}
CPP
# Sequences with the same elements in another order are different values.
refuse "is not proven" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, @Fn<@Seq<T>, @N> f) proves (f(concat(s, t)) == f(concat(t, s)));
CPP
# A fact at another term, and at a term of another element type.
refuse "the evidence states another proposition than the goal" <<'CPP'
law bad(@Type T, @Fn<@Seq<T>, @Prop> p, @Seq<T> s, @Seq<T> t)
    expects (h : forall(@Seq<T> x){ p(x) })
    proves (p(concat(s, t)))
{
    exact h(concat(t, s));
}
CPP
refuse "an argument is not of the domain that the fact quantifies" <<'CPP'
law bad(@Type T, @Fn<@Seq<T>, @Prop> p, @Seq<T> s, @Seq<@Z> m)
    expects (h : forall(@Seq<T> x){ p(x) })
    proves (p(concat(s, s)))
{
    exact h(concat(m, m));
}
CPP

# The reader types a term before it computes anything from it: a segment under
# another bound than its length, and a read whose witness no guard gives, are
# refused by their own checks. Every edit keeps the length of the
# certificate, so the framing still reads.
cat > whole.cpp <<'CPP'
law whole(@Type T, @Seq<T> s, @Seq<T> t, @Fn<@Seq<T>, @N> f) proves (f(concat(s, t)) == f(concat(s, t)));
CPP
proven whole 1
tamper() {
    local name=$1 reason=$2 from=$3 to=$4
    awk -v from="$from" -v to="$to" '
        !edited && (at = index($0, from)) {
            $0 = substr($0, 1, at - 1) to substr($0, at + length(from))
            edited = 1
        }
        { print }' whole.c++20.ev > "$name.ev"
    if cmp -s whole.c++20.ev "$name.ev" || test "$(wc -c < whole.c++20.ev)" != "$(wc -c < "$name.ev")" ||
        "$recheck" "$name.ev" > "$name.log" 2>&1 ||
        ! grep -Fxq "cppl-recheck: rejected: $reason" "$name.log"; then
        cat "$name.log" >&2
        exit 1
    fi
}
tamper bound 'segment guard is not its bound' \
    '(lt 0 (ref 4) (size 0 (ref 1)))' '(lt 0 (ref 4) (size 0 (ref 2)))'
tamper witness 'missing lexical witness' '(guard_witness 0)' '(guard_witness 1)'
