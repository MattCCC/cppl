#!/usr/bin/env bash
# SPEC: COLLECTION-002 COLLECTION-003 COLLECTION-005 COLLTERM-001 COLLTERM-002 COLLTERM-004 COLLTERM-007
# A typed Law writes a collection by its elements: `@Seq<T>{a, b}`,
# `@Set<T>{a, b}`, `@Map<K, V>{}`, or `{}` where its context gives the type. An
# observation of a literal is computed from its elements, and a literal that
# nothing observes is the collection term it denotes. No literal reaches the
# certificate, and a literal that no typed Law reads is refused by name.
set -euo pipefail
cppl=$1
recheck=$5
mkdir -p "$3"
cd "$(mktemp -d "$3/literals.XXXXXXXX")"

# proven NAME COUNT: NAME.cpp is proven in each standard, assumption-free in
# each of its COUNT obligations, always with the same certificate, and that
# certificate names no literal and no witness of the compiler's own.
proven() {
    local name=$1 count=$2 std
    for std in c++17 c++20 c++23; do
        "$cppl" -std=$std -fsyntax-only $name.cpp --cppl-emit-evidence=$name.$std.ev
        "$recheck" $name.$std.ev > $name.$std
        grep -Fq "$count proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $count obligations," \
            $name.$std
    done
    cmp $name.c++17.ev $name.c++20.ev
    cmp $name.c++20.ev $name.c++23.ev
    if grep -Eq '\((@Seq|@Set|@Map|\{\}|awaiting_witness|evident_witness)[ )]' $name.c++20.ev; then
        echo "the certificate of $name names a literal or a pending witness" >&2
        exit 1
    fi
}

# Every observation of a literal with its type: its size, a read under a
# written bound, at a numeral and at a finite index below its size, membership
# with and without elements, `==` and the constructions over it. A read at a
# numeral needs no fact, and no read of an empty literal is ever defined.
cat > observed.cpp <<'CPP'
law sized(@Type T, T a, T b) proves (size(@Seq<T>{a, b}) == @N(2));

law first(@Type T, T a, @N i) expects (h : i < size(@Seq<T>{a})) proves (@Seq<T>{a}[i] == a);

law second(@Type T, T a, T b) proves (@Seq<T>{a, b}[@N(1)] == b);

law integers(@Z a, @Z b) proves (@Seq<@Z>{a, b}[@N(1)] == b);

law indexed(@Z a, @Fin<@N(1)> i) proves (@Seq<@Z>{a}[value(i)] == a);

law never(@Type T, T a, @N i) expects (h : i < size(@Seq<T>{})) proves (@Seq<T>{}[i] == a);

law member(@Z a, @Z b) proves (contains(@Set<@Z>{a, b}, b));

law stranger(@Z a, @Z b, @Z x) expects (h : x != a, g : x != b) proves (!contains(@Set<@Z>{a, b}, x));

law nobody(@Z x) proves (!contains(@Set<@Z>{}, x) && !contains(@Map<@Z, @N>{}, x));

law unordered(@Z a, @Z b) proves (@Set<@Z>{a, b} == @Set<@Z>{b, a});

law flag(bool p) proves (contains(@Set<bool>{p, true}, true));

law joined(@Type T, T a, T b) proves (concat(@Seq<T>{a}, @Seq<T>{b}) == @Seq<T>{a, b});

law inserted(@Set<@Z> a, @Z x) proves (insert(a, x) == set_union(a, @Set<@Z>{x}));

law filtered(@Z a, @Fn<@Z, bool> p) expects (h : holds(p(a))) proves (contains(filter(@Set<@Z>{a}, p), a));

law mapped(@Type T, @Type U, T a, @Fn<T, U> f) proves (transform(@Seq<T>{a}, f) == @Seq<U>{f(a)});

law difference(@N a, @N b) proves (@Seq<@N>{natSub(a, b)}[@N(0)] == natSub(a, b));
CPP
proven observed 16

# `{}` takes the type of the other operand, of the value stored beside it, of
# the function applied to its elements, of the element it replaces, of the
# parameter it is passed to, of the result of its definition, of the other arm
# or of the element type of the literal around it. A literal that nothing
# observes is a value: equal literals are equal arguments.
cat > empty.cpp <<'CPP'
law union_unit(@Set<@Z> a) proves (set_union(a, {}) == a);

law concat_unit(@Type T, @Seq<T> s) proves (concat(s, {}) == s);

law compared(@Type T, @Seq<T> s) expects (h : s == {}) proves (size(s) == @N(0));

law keyed(@N k, @Z v) proves (contains(put({}, k, v), k));

law lone(@Z x) proves (insert({}, x) == @Set<@Z>{x});

law images(@Type T, @Type U, @Fn<T, U> f) proves (transform({}, f) == @Seq<U>{});

law cleared(@Type T, @Seq<@Seq<T>> m, @N i) expects (h : i < size(m)) proves (size(update(m, i, {})[i]) == @N(0));

law stored(@N k, @Z v)
    expects (h : contains(put(@Map<@N, @Z>{}, k, v), k))
    proves (put(@Map<@N, @Z>{}, k, v)[k] == v);

@def nothing(@Type T) : @Seq<T> = {};

law returned(@Type T) proves (size(nothing(T)) == @N(0));

@def total(@Seq<@Z> s) : @N = size(s);

law passed(@Z x) proves (total({}) == @N(0));

law applied(@Type T, @Fn<@Seq<T>, @N> f) proves (f({}) == f(@Seq<T>{}));

law armed(bool p, @Seq<@Z> s, @Fn<@Seq<@Z>, @N> f)
    proves (f(holds(p) ? {} : s) == f(holds(p) ? @Seq<@Z>{} : s));

law rows(@Type T, @Seq<T> s) proves (@Seq<@Seq<T>>{s, {}}[@N(1)].size() == @N(0));

law valued(@Type T, T a, @Fn<@Seq<T>, @N> f) proves (f(@Seq<T>{a}) == f(@Seq<T>{a}));
CPP
proven empty 14
grep -Fq '(sequence_of ' empty.c++20.ev

# A literal is an argument of an earlier Law, where it is a value.
cat > argument.cpp <<'CPP'
law swapped(@Type T, @Seq<T> s, @Seq<T> t) proves (size(concat(s, t)) == size(t) + size(s));

law swapped_elements(@Type T, T a, T b)
    proves (size(concat(@Seq<T>{a}, @Seq<T>{b})) == size(@Seq<T>{b}) + size(@Seq<T>{a}))
{
    exact swapped(T, @Seq<T>{a}, @Seq<T>{b});
}
CPP
proven argument 2

refuse() {
    local reason=$1
    cat > bad.cpp
    for std in c++17 c++20 c++23; do
        cp observed.c++20.ev stale.ev
        if "$cppl" -std=$std -fsyntax-only bad.cpp --cppl-emit-evidence=stale.ev > error 2>&1 ||
            test -s stale.ev || ! grep -Fq "$reason" error; then
            cat bad.cpp error >&2
            exit 1
        fi
    done
}
# `{}` where nothing gives its type: under size, beside another `{}`, under
# erase, and as the parameter of a definition whose type names a binder.
refuse "the type of the literal '{}' is not given by its context" <<'CPP'
law bad(@Type T, @Seq<T> s) proves (size({}) == size(s));
CPP
refuse "the type of the literal '{}' is not given by its context" <<'CPP'
law bad(@Type T, @Seq<T> s) proves ({} == {});
CPP
refuse "the type of the literal '{}' is not given by its context" <<'CPP'
law bad(@Set<@Z> a, @Z x) proves (erase({}, x) == erase(a, x));
CPP
refuse "the type of the literal '{}' is not given by its context" <<'CPP'
@def same(@Type T, @Seq<T> s) : @Seq<T> = s;

law bad(@Type T, @Seq<T> s) proves (size(same(T, {})) == @N(0));
CPP
# The elements are values of the element type, and a set that is a value
# holds elements whose equality decides.
refuse "a literal of '@Seq' holds values of its element type (COLLECTION-002)" <<'CPP'
law bad(@Type T, T a, @Z b) proves (size(@Seq<T>{a, b}) == @N(2));
CPP
refuse "a literal of '@Set' holds values of its element type (COLLECTION-002)" <<'CPP'
law bad(@Z a, @N b) proves (contains(@Set<@Z>{a, b}, a));
CPP
refuse "a set literal that is a value here holds elements of @N, @Z or bool" <<'CPP'
law bad(@Type T, T a, @Fn<@Set<T>, @N> f) proves (f(@Set<T>{a}) == f(@Set<T>{a}));
CPP
# A read at a numeral that is not below the size, at an index of another
# finite type and at a variable needs its bound in scope.
refuse "this read of a constructed collection needs a proof of its bound in scope" <<'CPP'
law bad(@Type T, T a) proves (@Seq<T>{a}[@N(1)] == a);
CPP
refuse "this read of a constructed collection needs a proof of its bound in scope" <<'CPP'
law bad(@Z a, @Fin<@N(2)> i) proves (@Seq<@Z>{a}[value(i)] == a);
CPP
refuse "this read of a constructed collection needs a proof of its bound in scope" <<'CPP'
law bad(@Type T, T a, @N i) proves (@Seq<T>{a}[i] == a);
CPP
# A literal means its elements in order and nothing more.
refuse "is not proven" <<'CPP'
law bad(@Type T, T a, T b) proves (@Seq<T>{a, b} == @Seq<T>{b, a});
CPP
refuse "is not proven" <<'CPP'
law bad(@Type T, T a, T b) proves (@Seq<T>{a, b}[@N(0)] == b);
CPP
refuse "is not proven" <<'CPP'
law bad(@Z a, @Z b) proves (size(@Seq<@Z>{a, b}) == @N(3));
CPP
refuse "is not proven" <<'CPP'
law bad(@Z a, @Z b) proves (contains(@Set<@Z>{a}, b));
CPP
refuse "is not proven" <<'CPP'
law bad(@Z a) proves (contains(@Set<@Z>{}, a));
CPP
refuse "is not proven" <<'CPP'
law bad(@Type T, T a, T b, @Fn<@Seq<T>, @N> f) proves (f(@Seq<T>{a}) == f(@Seq<T>{b}));
CPP
# What is not a typed Law reads no literal: a Law about a quotient over one
# scalar, a lift over it, a Law that writes a dictionary and a definition that
# only such a Law uses. A definition that no Law uses is refused as unused.
refuse "a collection literal is read only in a typed Law and the definitions it uses" <<'CPP'
@quotient Same(@Z x, @Z y) = x == y;
@lift next(Same x) : @Z = x + @Z(1);

law bad(Same a, @Z b) proves (next(a) == next(a) && size(@Seq<@Z>{b}) == @N(1));
CPP
refuse "a collection literal is read only in a typed Law and the definitions it uses" <<'CPP'
@quotient Same(@Z x, @Z y) = x == y;
@lift counted(Same x) : @N = size(@Seq<@Z>{x});

law bad(Same a) proves (counted(a) == @N(1));
CPP
refuse "a collection literal is read only in a typed Law and the definitions it uses" <<'CPP'
@structure Pick(@Type T) { T a; T b; }
@def left(@Type T, @Instance<Pick<T>> p) : T = p.a;

law bad(@Z x) proves (left(@Z, Pick(x, x)) == x && @Seq<@Z>{x} == @Seq<@Z>{x});
CPP
refuse "a collection literal is read only in a typed Law and the definitions it uses" <<'CPP'
@structure Pick(@Type T) { T a; T b; }
@def left(@Type T, @Instance<Pick<T>> p) : T = p.a;
@def nothing(@Z x) : @Seq<@Z> = {};

law bad(@Z x) proves (left(@Z, Pick(x, x)) == x && nothing(x) == nothing(x));
CPP
refuse "bad.cpp:1:1: error [cppl-syntax]: mathematical declaration 'nothing': unused declaration (SCHEMA-018)" <<'CPP'
@def nothing(@Z x) : @Seq<@Z> = {};

law fine(@Z x) proves (x == x);
CPP
