#!/usr/bin/env bash
# SPEC: SCHEMA-085 SCHEMA-093 SCHEMA-076 SCHEMA-030 CXXTYPE-016
# SPEC: COLLECTION-001 COLLECTION-004 COLLTERM-001 COLLTERM-002 COLLTERM-009
# The constructions of a mathematical collection are observed through
# size, at, contains and '==': each observation becomes its meaning over the
# operands, the reader checks only nodes it already knows, refusals by name.
# A read of a collection that was itself read from a construction owes its
# bound as written, and a construction that nothing observes is the
# collection term it denotes.
set -euo pipefail
cppl=$1
recheck=$5
mkdir -p "$3"
cd "$(mktemp -d "$3/constructions.XXXXXXXX")"

cat > constructions.cpp <<'CPP'
law cat_size(@Type T, @Seq<T> s, @Seq<T> t) proves (size(concat(s, t)) == size(s) + size(t));

law cat_left(@Type T, @Seq<T> s, @Seq<T> t, @N i)
    expects (h : i < size(s), g : i < size(concat(s, t)))
    proves (concat(s, t)[i] == s[i]);

law cat_right(@Type T, @Seq<@Z> s, @Seq<@Z> t, @N i)
    expects (a : size(s) <= i, g : i < size(s) + size(t), h : natSub(i, size(s)) < size(t))
    proves (at(concat(s, t), i) == at(t, natSub(i, size(s)), h));

law cat_self(@Type T, @Seq<T> s, @Seq<T> t) proves (concat(s, t) == concat(s, t));

law cat_size_member(@Type T, @Seq<T> s, @Seq<T> t) proves (concat(s, t).size() == t.size() + s.size());

law upd_size(@Type T, @Seq<T> s, @N i, T v) proves (size(update(s, i, v)) == size(s));

law upd_same(@Type T, @Seq<T> s, @N i, T v) expects (h : i < size(s)) proves (update(s, i, v)[i] == v);

law upd_other(@Type T, @Seq<T> s, @N i, @N j, T v)
    expects (h : j < size(s), d : i != j)
    proves (update(s, i, v)[j] == s[j]);

law upd_twice(@Type T, @Seq<T> s, @N i, T v, T w) proves (update(update(s, i, v), i, w) == update(s, i, w));

law upd_reverse_size(@Type T, @Seq<T> s, @N i, T v) proves (size(reverse(update(s, i, v))) == size(s));

law rev_size(@Type T, @Seq<T> s) proves (size(reverse(s)) == size(s));

law rev_last(@Type T, @Seq<@Z> s, @N i)
    expects (h : i < size(s), g : natSub(size(s), i + @N(1)) < size(s))
    proves (reverse(s)[i] == at(s, natSub(size(s), i + @N(1)), g));

law map_read(@Type T, @Type U, @Seq<T> s, @Fn<T, U> f, @N i)
    expects (h : i < size(s))
    proves (transform(s, f)[i] == f(s[i]));

law map_size(@Type T, @Type U, @Seq<T> s, @Fn<T, U> f) proves (size(transform(s, f)) == size(s));

law map_concat(@Type T, @Type U, @Seq<T> s, @Seq<T> t, @Fn<T, U> f)
    proves (size(transform(concat(s, t), f)) == size(transform(s, f)) + size(transform(t, f)));

law ins_has(@Type T, @Set<@Z> a, @Z x) proves (contains(insert(a, x), x));

law ins_keeps(@Type T, @Set<@Z> a, @Z x, @Z y) expects (contains(a, y)) proves (insert(a, x).contains(y));

law erase_gone(@Type T, @Set<@Z> a, @Z x) proves (!contains(erase(a, x), x));

law union_comm(@Type T, @Set<@Z> a, @Set<@Z> b) proves (set_union(a, b) == set_union(b, a));

law inter_sub(@Type T, @Set<@Z> a, @Set<@Z> b, @Z y)
    expects (contains(set_intersection(a, b), y))
    proves (contains(a, y) && contains(b, y));

law diff_disjoint(@Type T, @Set<@Z> a, @Set<@Z> b, @Z y)
    expects (contains(set_difference(a, b), y))
    proves (!contains(b, y));

law ins_idem(@Type T, @Set<@Z> a, @Z x) proves (insert(insert(a, x), x) == insert(a, x));

law filter_keeps(@Type T, @Set<@Z> a, @Fn<@Z, bool> p, @Z y) expects (contains(filter(a, p), y)) proves (contains(a, y));

law put_has(@Type T, @Map<@N, @Z> m, @N k, @Z v) proves (contains(put(m, k, v), k));

law put_read(@Type T, @Map<@N, @Z> m, @N k, @Z v) proves (contains(put(m, k, v), k) ==> put(m, k, v)[k] == v);

law put_other(@Type T, @Map<@N, @Z> m, @N k, @N j, @Z v)
    expects (h : contains(m, j), d : j != k, g : contains(put(m, k, v), j))
    proves (at(put(m, k, v), j) == at(m, j, h));

law erase_read(@Type T, @Map<@N, @Z> m, @N k, @N j)
    expects (h : contains(erase(m, k), j), g : contains(m, j))
    proves (at(erase(m, k), j, h) == m[j]);

law keys_same(@Type T, @Map<@N, @Z> m, @N k) proves (contains(keys(m), k) <==> contains(m, k));

law put_twice(@Type T, @Map<@N, @Z> m, @N k, @Z v, @Z w) proves (put(put(m, k, v), k, w) == put(m, k, w));
CPP

for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only constructions.cpp --cppl-emit-evidence=constructions.$std.ev
    "$recheck" constructions.$std.ev > report.$std
    grep -Fq '29 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 29 obligations,' \
        report.$std
done
cmp constructions.c++17.ev constructions.c++20.ev
cmp constructions.c++20.ev constructions.c++23.ev
# No construction reaches the certificate: the reader checks only the
# observations it already knows.
for name in concat update reverse transform insert erase set_union set_intersection set_difference filter put keys; do
    if grep -Eq "\\($name[ )]" constructions.c++20.ev; then
        echo "the certificate names the construction '$name'" >&2
        exit 1
    fi
done

# Interaction: a parameter or a @def of a construction's name stays itself,
# and constructions compose with the notation and with each other.
cat > names.cpp <<'CPP'
law shadow(@Type T, @Fn<@N, @N> reverse, @N x) proves (reverse(x) == reverse(x));

@def filter(@N x) : @N = x + @N(1);
law defined(@N x) proves (filter(x) == x + @N(1));

law nested(@Type T, @Seq<T> s, @Seq<T> t, @N i, T v)
    proves (reverse(update(concat(s, t), i, v)).size() == s.size() + t.size());

law keyed(@Type T, @Map<@N, @Z> m, @N k, @N j, @Z v) expects (contains(m, j)) proves (keys(put(m, k, v)).contains(j));
CPP
for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only names.cpp --cppl-emit-evidence=names.$std.ev
    "$recheck" names.$std.ev > names.$std
    grep -Fq '4 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 4 obligations,' \
        names.$std
done
cmp names.c++17.ev names.c++20.ev
cmp names.c++20.ev names.c++23.ev

# A construction alone makes a Law over collection parameters a typed Law:
# no type or function parameter is needed. A C++ Law without a mathematical
# domain keeps calling a pure C++ function of a construction's name.
cat > untyped.cpp <<'CPP'
pure long long update(long long x) {
    return x;
}

law cxx_update(long long x) proves (update(x) == x);

law union_comm(@Set<@Z> a, @Set<@Z> b) proves (set_union(a, b) == set_union(b, a));

law inter_assoc(@Set<@Z> a, @Set<@Z> b, @Set<@Z> c)
    proves (set_intersection(set_intersection(a, b), c) == set_intersection(a, set_intersection(b, c)));

law de_morgan(@Set<@Z> a, @Set<@Z> b, @Set<@Z> c)
    proves (set_difference(a, set_union(b, c)) == set_intersection(set_difference(a, b), set_difference(a, c)));

law ins_member(@Set<@Z> a, @Z x) proves (contains(insert(a, x), x));

law erase_put(@Map<@N, @Z> m, @N k, @Z v) proves (erase(put(m, k, v), k) == erase(m, k));

law keys_put(@Map<@N, @Z> m, @N k, @Z v) proves (keys(put(m, k, v)) == insert(keys(m), k));

law cat_size(@Seq<@Z> s, @Seq<@Z> t) proves (size(concat(s, t)) == size(s) + size(t));
CPP
for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only untyped.cpp --cppl-emit-evidence=untyped.$std.ev
    "$recheck" untyped.$std.ev > untyped.$std
    grep -Fq '8 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 8 obligations,' \
        untyped.$std
done
cmp untyped.c++17.ev untyped.c++20.ev
cmp untyped.c++20.ev untyped.c++23.ev

# The membership of a sequence is the existential over its indices, with
# the same certificate as that existential written out, in both notations.
cat > membership.cpp <<'CPP'
law has_read(@Type T, @Seq<T> s, @N i) expects (h : i < size(s)) proves (contains(s, s[i]));

law member_notation(@Type T, @Seq<T> s, T x) expects (h : contains(s, x)) proves (s.contains(x));

law reversed(@Type T, @Seq<T> s, T x) expects (h : contains(reverse(s), x)) proves (reverse(s).contains(x));

law updated(@Type T, @Seq<T> s, @N i, T v) expects (h : i < size(s)) proves (contains(update(s, i, v), v));

law ints(@Seq<@Z> s, @N i) expects (h : i < size(s)) proves (contains(s, s[i]));
CPP
for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only membership.cpp --cppl-emit-evidence=membership.$std.ev
    "$recheck" membership.$std.ev > membership.$std
    grep -Fq '5 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 5 obligations,' \
        membership.$std
done
cmp membership.c++17.ev membership.c++20.ev
cmp membership.c++20.ev membership.c++23.ev
mkdir functional written
cat > functional/member.cpp <<'CPP'
law member(@Type T, @Seq<T> s, T x) expects (h : contains(s, x)) proves (s.contains(x));
CPP
cat > written/member.cpp <<'CPP'
law member(@Type T, @Seq<T> s, T x)
    expects (h : exists(@N j){ j < size(s) && s[j] == x })
    proves (exists(@N j){ j < size(s) && s[j] == x });
CPP
for spelling in functional written; do
    (cd $spelling && "$cppl" -std=c++20 -fsyntax-only member.cpp --cppl-emit-evidence=member.ev &&
        "$recheck" member.ev > member.report)
    grep -Fq '1 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 1 obligations,' \
        $spelling/member.report
done
cmp functional/member.ev written/member.ev

# A slice is defined where `b <= e <= size(s)`; it has `e - b` elements,
# element `j` being element `b + j` of s.
cat > slices.cpp <<'CPP'
law slice_size(@Type T, @Seq<T> s, @N b, @N e)
    expects (h : b <= e, g : e <= size(s))
    proves (size(slice(s, b, e)) == natSub(e, b));

law slice_read(@Type T, @Seq<T> s, @N b, @N e, @N j)
    expects (h : b <= e, g : e <= size(s), k : j < natSub(e, b))
    proves (b + j < size(s) ==> slice(s, b, e)[j] == s[b + j]);

law slice_all(@Type T, @Seq<T> s) proves (slice(s, @N(0), size(s)) == s);

law slice_empty(@Type T, @Seq<T> s, @N b) expects (h : b <= size(s)) proves (slice(s, b, b).size() == @N(0));

law slice_prefix(@Seq<@Z> s, @Seq<@Z> t)
    expects (h : size(s) <= size(s) + size(t))
    proves (slice(concat(s, t), @N(0), size(s)) == s);

law slice_guarded(@Type T, @Seq<T> s, @N e) proves (e <= size(s) ==> size(slice(s, @N(0), e)) == e);
CPP
for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only slices.cpp --cppl-emit-evidence=slices.$std.ev
    "$recheck" slices.$std.ev > slices.$std
    grep -Fq '6 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 6 obligations,' \
        slices.$std
done
cmp slices.c++17.ev slices.c++20.ev
cmp slices.c++20.ev slices.c++23.ev
if grep -Eq "\\(slice[ )]" slices.c++20.ev; then
    echo "the certificate names the construction 'slice'" >&2
    exit 1
fi

# proven NAME COUNT: NAME.cpp is proven in each standard, assumption-free in
# each of its COUNT obligations, and always with the same certificate.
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
}

# Membership after erase expands to several guards. The complete run
# must enclose the comparison and refer to this map and this key.
cat > erased.cpp <<'CPP'
law after_erase(@Type T, @Map<@N, @Z> m, @N k, @N j)
    expects (h : contains(m, j))
    proves (contains(erase(m, k), j) ==> erase(m, k)[j] == m[j]);
law after_two(@Type T, @Map<@N, @Z> m, @N k, @N l, @N j)
    expects (h : contains(m, j))
    proves (contains(erase(erase(m, k), l), j) ==> erase(erase(m, k), l)[j] == m[j]);
CPP
proven erased 2
"$cppl" -std=c++26 -fsyntax-only erased.cpp --cppl-emit-evidence=erased.c++26.ev
cmp erased.c++23.ev erased.c++26.ev

# A read whose collection or index reads a construction (COLLECTION-001). Its
# bound is a fact in scope that states it as written: a premise, or the guard
# of an implication.
cat > nested.cpp <<'CPP'
law nested_left(@Type T, @Seq<@Seq<T>> m, @Seq<@Seq<T>> n, @N i, @N j)
    expects (h : i < size(m), g : i < size(concat(m, n)), k : j < size(concat(m, n)[i]), l : j < size(m[i]))
    proves (concat(m, n)[i][j] == m[i][j]);

law nested_member(@Type T, @Seq<@Seq<T>> m, @Seq<@Seq<T>> n, @N i, T x)
    expects (h : i < size(m), g : i < size(concat(m, n)), k : contains(m[i], x))
    proves (contains(concat(m, n)[i], x));

law nested_guarded(@Type T, @Seq<@Seq<T>> m, @N i, @N j)
    expects (h : i < size(concat(m, m)))
    proves (j < size(concat(m, m)[i]) ==> concat(m, m)[i][j] == concat(m, m)[i][j]);

law nested_index(@Type T, @Seq<T> s, @Seq<@N> a, @Seq<@N> b, @N i)
    expects (h : i < size(a), g : i < size(concat(a, b)), k : concat(a, b)[i] < size(s), l : a[i] < size(s))
    proves (s[concat(a, b)[i]] == s[a[i]]);

law nested_operand(@Type T, @Seq<T> s, @Seq<T> t, @N i, @N j)
    expects (h : j < size(concat(s, t)))
    proves (update(s, i, concat(s, t)[j]) == update(s, i, concat(s, t)[j]));
CPP
proven nested 5

# A construction that nothing observes is a value (COLLECTION-004): an
# argument of a function, the body of a function literal, a stored element.
# Equal terms are one value, and a concatenation keeps one flat term.
cat > values.cpp <<'CPP'
law value_argument(@Type T, @Seq<T> s, @Seq<T> t, @Fn<@Seq<T>, @N> f) proves (f(concat(s, t)) == f(concat(s, t)));

law value_associates(@Type T, @Seq<T> s, @Seq<T> t, @Seq<T> u, @Fn<@Seq<T>, @N> f)
    proves (f(concat(s, concat(t, u))) == f(concat(concat(s, t), u)));

@def total(@Fn<@Set<@Z>, @Set<@Z>> u) : @Prop = forall(@Set<@Z> a) { u(a) == u(a) };

law value_lambda(@Set<@Z> c) proves (total(lambda(@Set<@Z> a){ insert(a, @Z(1)) }));

law value_stored(@Type T, @Seq<@Seq<T>> m, @Seq<T> s, @Seq<T> t, @N i)
    proves (size(update(m, i, concat(s, t))) == size(m));
CPP
proven values 4
# Neither file leaves a construction or a pending witness in its
# certificate; only a value is a collection term there.
for name in nested values; do
    if grep -Eq '\((concat|update|insert|awaiting_witness|evident_witness)[ )]' $name.c++20.ev; then
        echo "the certificate of $name names a construction or a pending witness" >&2
        exit 1
    fi
done
grep -Fq '(sequence_of ' values.c++20.ev
grep -Fq '(set_of ' values.c++20.ev
if grep -Eq '\((sequence_of|set_of|map_of) ' nested.c++20.ev; then
    echo "an observed construction reached the certificate as a collection term" >&2
    exit 1
fi

refuse() {
    local reason=$1
    cat > bad.cpp
    for std in c++17 c++20 c++23; do
        cp constructions.c++20.ev stale.ev
        if "$cppl" -std=$std -fsyntax-only bad.cpp --cppl-emit-evidence=stale.ev > error 2>&1 ||
            test -s stale.ev || ! grep -Fq "$reason" error; then
            cat bad.cpp error >&2
            exit 1
        fi
    done
}
# A read of a construction needs its bound stated exactly in scope.
refuse "this read of a constructed collection needs a proof of its bound in scope" <<'CPP'
law partial(@Type T, @Map<@N, @Z> m, @N k, @N j)
    proves (contains(m, j) ==> erase(m, k)[j] == m[j]);
CPP
refuse "this read of a constructed collection needs a proof of its bound in scope" <<'CPP'
law other_key(@Type T, @Map<@N, @Z> m, @N k, @N l, @N j)
    proves (contains(erase(m, l), j) ==> erase(m, k)[j] == m[j]);
CPP
refuse "this read of a constructed collection needs a proof of its bound in scope" <<'CPP'
law other_map(@Type T, @Map<@N, @Z> m, @Map<@N, @Z> n, @N k, @N j)
    proves (contains(erase(n, k), j) ==> erase(m, k)[j] == n[j]);
CPP
refuse "this read of a constructed collection needs a proof of its bound in scope" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, @N i, T x) proves (concat(s, t)[i] == x);
CPP
refuse "this read of a constructed collection needs a proof of its bound in scope" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, @N i, T x) expects (h : i < size(t) + size(s)) proves (concat(s, t)[i] == x);
CPP
refuse "this read of a constructed collection needs a proof of its bound in scope" <<'CPP'
law bad(@Type T, @Map<@N, @Z> m, @N k, @N j, @Z v) expects (h : contains(m, j)) proves (put(m, k, v)[j] == v);
CPP
refuse "missing or mismatched proof of the bound of this read (SCHEMA-085)" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, @N i, T x) expects (h : i < size(s)) proves (at(concat(s, t), i, h) == x);
CPP
# Extensional equality keeps every part of its meaning: sizes, reads,
# membership and the values at common keys.
refuse "typed Law is not proven" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t) proves (concat(s, t) == s);
CPP
refuse "typed Law is not proven" <<'CPP'
law bad(@Type T, @Seq<T> s, @N i, T v) proves (update(s, i, v) == s);
CPP
refuse "typed Law is not proven" <<'CPP'
law bad(@Type T, @Set<@Z> a, @Z x) proves (insert(a, x) == a);
CPP
refuse "typed Law is not proven" <<'CPP'
law bad(@Type T, @Set<@Z> a, @Set<@Z> b) proves (set_difference(a, b) == set_difference(b, a));
CPP
refuse "typed Law is not proven" <<'CPP'
law bad(@Set<@Z> a, @Set<@Z> b) proves (set_union(a, b) == set_intersection(b, a));
CPP
refuse "typed Law is not proven" <<'CPP'
law bad(@Type T, @Map<@N, @Z> m, @N k, @Z v) expects (contains(m, k)) proves (put(m, k, v) == m);
CPP
# The bound of a read must enclose the comparison that holds the read.
refuse "a read of a constructed collection is witnessed inside the comparison that holds it" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, @N i, T x) proves (branch(i < size(concat(s, t)), h, concat(s, t)[i], x) == x);
CPP
refuse "a read of a constructed collection is witnessed inside the comparison that holds it" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, @N i, T x) proves ((i < size(concat(s, t)) ? concat(s, t)[i] : x) == x);
CPP
# COLLECTION-001. The bound of a nested read is stated in scope as written,
# by the named witness where one is written, and encloses the comparison.
refuse "this read of a collection read from a constructed collection needs its bound in scope as written" <<'CPP'
law bad(@Type T, @Seq<@Seq<T>> m, @N i, @N j, T x)
    expects (h : i < size(concat(m, m)))
    proves (concat(m, m)[i][j] == x);
CPP
refuse "this read of a collection read from a constructed collection needs its bound in scope as written" <<'CPP'
law bad(@Type T, @Seq<@Seq<T>> m, @N i, @N j, T x)
    expects (h : i < size(m), g : i < size(concat(m, m)), k : j < size(m[i]))
    proves (concat(m, m)[i][j] == x);
CPP
refuse "missing or mismatched proof of the bound of this read (COLLECTION-001)" <<'CPP'
law bad(@Type T, @Seq<@Seq<T>> m, @N i, @N j, T x)
    expects (h : i < size(concat(m, m)), k : j < size(m))
    proves (at(concat(m, m)[i], j, k) == x);
CPP
refuse "a read of a collection read from a constructed collection is witnessed inside the comparison that holds it" <<'CPP'
law bad(@Type T, @Seq<@Seq<T>> m, @N i, @N j, T x)
    expects (h : i < size(concat(m, m)))
    proves ((j < size(concat(m, m)[i]) ? concat(m, m)[i][j] : x) == x);
CPP
refuse "typed Law is not proven" <<'CPP'
law bad(@Type T, @Seq<@Seq<T>> m, @N i, @N j, T x)
    expects (h : i < size(concat(m, m)))
    proves (j < size(concat(m, m)[i]) ==> concat(m, m)[i][j] == x);
CPP
refuse "a set or map has no size in a typed Law: it denotes its membership, not a count (SCHEMA-085)" <<'CPP'
law bad(@Type T, @Set<@Z> a, @Z x) proves (size(insert(a, x)) == size(insert(a, x)));
CPP
refuse "typed Law is not proven" <<'CPP'
law bad(@Type T, @Seq<T> s, T x) proves (contains(s, x));
CPP
refuse "law 'bad' is not proven" <<'CPP'
law bad(@Seq<@Z> s, @N i, @Z v) expects (h : i < size(s)) proves (contains(update(s, i, v), s[i]));
CPP
refuse "typed Law is not proven" <<'CPP'
law bad(@Type T, @Seq<@Seq<T>> m, @N i, T x) expects (h : i < size(concat(m, m))) proves (contains(concat(m, m)[i], x));
CPP
# COLLECTION-004. A construction as an argument of an earlier Law is a value,
# and the equality of one term with itself stays that equality (COLLTERM-009),
# while '==' of two constructions is written extensionally: these two
# statements differ.
refuse "instantiated result differs from the requested goal" <<'CPP'
law same(@Type T, @Seq<T> s) proves (s == s);

law client(@Type A, @Type B, @Seq<A> s, @Fn<A, B> f) proves (transform(s, f) == transform(s, f))
{
    exact same(B, transform(s, f));
}
CPP
# A value reads no construction, and what has no term is refused by name.
refuse "a collection construction that is a value here reads no constructed collection" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, @N i, @N j, @Fn<@Seq<T>, @N> f)
    expects (h : j < size(concat(s, t)))
    proves (f(update(s, i, concat(s, t)[j])) == f(s));
CPP
refuse "'slice' denotes no collection term: it is defined only under facts about its bounds" <<'CPP'
law bad(@Type T, @Seq<T> s, @Fn<@Seq<T>, @N> f) proves (f(slice(s, @N(0), size(s))) == f(s));
CPP
refuse "'filter' with a predicate that returns a proposition denotes no term: its membership does not decide" <<'CPP'
law bad(@Set<@Z> a, @Fn<@Z, @Prop> p, @Fn<@Set<@Z>, @N> f) proves (f(filter(a, p)) == f(filter(a, p)));
CPP
refuse "'insert', 'erase' and 'put' build a term over a scalar element or key type only" <<'CPP'
law bad(@Type T, @Set<T> a, T x, @Fn<@Set<T>, @N> f) proves (f(insert(a, x)) == f(insert(a, x)));
CPP
refuse "a collection construction that is a value here denotes a collection term of more than 1024 nodes" <<'CPP'
law bad(@Type T, @Seq<T> s, @Fn<@Seq<T>, @N> f)
    proves (f(reverse(reverse(reverse(reverse(reverse(reverse(s))))))) == f(s));
CPP
# Two different values stay different arguments, whichever reading refuses it.
refuse "is not proven" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, @Fn<@Seq<T>, @N> f) proves (f(concat(s, t)) == f(concat(t, s)));
CPP
# A slice needs both of its bounds in scope.
refuse "'slice(s, b, e)' is defined where 'b <= e' and 'e <= size(s)'" <<'CPP'
law bad(@Type T, @Seq<T> s, @N b, @N e) expects (h : b <= e) proves (size(slice(s, b, e)) == natSub(e, b));
CPP
refuse "'slice(s, b, e)' is defined where 'b <= e' and 'e <= size(s)'" <<'CPP'
law bad(@Type T, @Seq<T> s, @N b, @N e) expects (g : e <= size(s)) proves (size(slice(s, b, e)) == natSub(e, b));
CPP
refuse "'slice(s, b, e)' is defined where 'b <= e' and 'e <= size(s)'" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, @N e) expects (g : e <= size(s)) proves (size(slice(concat(s, t), @N(0), e)) == e);
CPP
refuse "'slice(s, b, e)' takes natural bounds (SCHEMA-085)" <<'CPP'
law bad(@Type T, @Seq<T> s, @Z b) proves (size(slice(s, b, b)) == size(s));
CPP
refuse "'slice' takes 3 arguments (SCHEMA-085)" <<'CPP'
law bad(@Type T, @Seq<T> s, @N b) proves (size(slice(s, b)) == size(s));
CPP
refuse "typed Law is not proven" <<'CPP'
law bad(@Type T, @Seq<T> s, @N b) expects (h : b <= size(s)) proves (slice(s, b, size(s)) == s);
CPP
refuse "'update(s, i, v)' writes a value of the element type of s (SCHEMA-085)" <<'CPP'
law bad(@Type T, @Seq<@Seq<T>> m, @Seq<@Z> s, @Seq<@Z> t, @N i) proves (size(update(m, i, concat(s, t))) == size(m));
CPP
refuse "'concat(s, t)' joins two sequences of one element type (SCHEMA-085)" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<@Z> t) proves (size(concat(s, t)) == size(s));
CPP
refuse "'concat' takes 2 arguments (SCHEMA-085)" <<'CPP'
law bad(@Type T, @Seq<T> s) proves (size(concat(s)) == size(s));
CPP
refuse "'insert' builds a set from a set (SCHEMA-085)" <<'CPP'
law bad(@Type T, @Seq<@Z> s, @Z x) proves (contains(insert(s, x), x));
CPP
refuse "'transform(s, f)' applies a function parameter f of type @Fn<T, U>" <<'CPP'
law bad(@Type T, @Seq<@Z> s, @Fn<@N, @N> f) proves (size(transform(s, f)) == size(s));
CPP
refuse "'put(m, k, v)' stores a value of the map's value type (SCHEMA-085)" <<'CPP'
law bad(@Type T, @Map<@N, @Z> m, @N k, @N v) proves (contains(put(m, k, v), k));
CPP

# The reader resolves every guard of a lifted read itself: another guard,
# or none, is refused even when the certificate is otherwise intact.
cat > lifted.cpp <<'CPP'
law cat_left(@Type T, @Seq<T> s, @Seq<T> t, @N i)
    expects (h : i < size(s), g : i < size(concat(s, t)))
    proves (concat(s, t)[i] == s[i]);
CPP
proven lifted 1
grep -Fq '(guard_witness 2)' lifted.c++20.ev
# The bound of a nested read stands in the condition of its case, after that
# condition itself, and its witness is resolved in the same way.
cat > dependent.cpp <<'CPP'
law nested_left(@Type T, @Seq<@Seq<T>> m, @Seq<@Seq<T>> n, @N i, @N j)
    expects (h : i < size(m), g : i < size(concat(m, n)), k : j < size(concat(m, n)[i]), l : j < size(m[i]))
    proves (concat(m, n)[i][j] == m[i][j]);
CPP
proven dependent 1
test "$(grep -Fo '(guard_witness 1)' dependent.c++20.ev | wc -l)" -eq 1
tamper() {
    local source=$1 name=$2 reason=$3
    shift 3
    sed "$@" $source.c++20.ev > $name.ev
    # The edit keeps every length, so the framing still reads and the
    # one refusal is the witness check itself.
    if cmp -s $source.c++20.ev $name.ev || test "$(wc -c < $source.c++20.ev)" != "$(wc -c < $name.ev)" ||
        "$recheck" $name.ev > $name.log 2>&1 || ! grep -Fxq "cppl-recheck: rejected: $reason" $name.log; then
        cat $name.log >&2
        exit 1
    fi
}
tamper lifted other-guard 'missing or mismatched index proof' -e 's/(guard_witness 2)/(guard_witness 1)/'
tamper lifted no-guard 'missing lexical witness' -e 's/(guard_witness 2)/(guard_witness 9)/'
tamper dependent inner-guard 'missing or mismatched index proof' -e 's/(guard_witness 1)/(guard_witness 0)/'
tamper dependent beyond-guard 'missing lexical witness' -e 's/(guard_witness 1)/(guard_witness 9)/'
