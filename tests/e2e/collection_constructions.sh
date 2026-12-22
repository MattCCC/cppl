#!/usr/bin/env bash
# SPEC: SCHEMA-085 SCHEMA-076 SCHEMA-030 CXXTYPE-016
# The constructions of a mathematical collection are observed through
# size, at, contains and '==': each observation becomes its meaning over the
# operands, the reader checks only nodes it already knows, refusals by name.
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
law bad(@Type T, @Map<@N, @Z> m, @N k, @Z v) expects (contains(m, k)) proves (put(m, k, v) == m);
CPP
# The bound of a read must enclose the comparison that holds the read.
refuse "a read of a constructed collection is witnessed inside the comparison that holds it" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, @N i, T x) proves (branch(i < size(concat(s, t)), h, concat(s, t)[i], x) == x);
CPP
refuse "a read of a constructed collection is witnessed inside the comparison that holds it" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, @N i, T x) proves ((i < size(concat(s, t)) ? concat(s, t)[i] : x) == x);
CPP
refuse "the collection and the index of a read read no constructed collection themselves (SCHEMA-085)" <<'CPP'
law bad(@Type T, @Seq<@Seq<T>> m, @N i, @N j, T x)
    expects (h : i < size(concat(m, m)))
    proves (j < size(concat(m, m)[i]) ==> concat(m, m)[i][j] == x);
CPP
refuse "a collection construction is observed only through size, at, contains and '=='" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, @Fn<@Seq<T>, @N> f) proves (f(concat(s, t)) == f(concat(s, t)));
CPP
refuse "'==' compares a constructed collection only with collections that read no constructed collection" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, @N i, @N j, T v)
    expects (h : j < size(concat(s, t)))
    proves (update(s, i, concat(s, t)[j]) == update(s, i, concat(s, t)[j]));
CPP
refuse "a set or map has no size in a typed Law: it denotes its membership, not a count (SCHEMA-085)" <<'CPP'
law bad(@Type T, @Set<@Z> a, @Z x) proves (size(insert(a, x)) == size(insert(a, x)));
CPP
refuse "a sequence has no membership in a typed Law" <<'CPP'
law bad(@Type T, @Seq<T> s, @Seq<T> t, T x) proves (contains(concat(s, t), x));
CPP
refuse "'update(s, i, v)' writes a value of the element type of s that is no construction (SCHEMA-085)" <<'CPP'
law bad(@Type T, @Seq<@Seq<T>> m, @Seq<T> s, @Seq<T> t, @N i) proves (size(update(m, i, concat(s, t))) == size(m));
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
"$cppl" -std=c++20 -fsyntax-only lifted.cpp --cppl-emit-evidence=lifted.ev
"$recheck" lifted.ev > lifted.report
grep -Fq '1 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 1 obligations,' \
    lifted.report
grep -Fq '(guard_witness 2)' lifted.ev
tamper() {
    local name=$1 reason=$2
    shift 2
    sed "$@" lifted.ev > $name.ev
    # The edit keeps every length, so the framing still reads and the
    # one refusal is the witness check itself.
    if cmp -s lifted.ev $name.ev || test "$(wc -c < lifted.ev)" != "$(wc -c < $name.ev)" ||
        "$recheck" $name.ev > $name.log 2>&1 || ! grep -Fxq "cppl-recheck: rejected: $reason" $name.log; then
        cat $name.log >&2
        exit 1
    fi
}
tamper other-guard 'missing or mismatched index proof' -e 's/(guard_witness 2)/(guard_witness 1)/'
tamper no-guard 'missing lexical witness' -e 's/(guard_witness 2)/(guard_witness 9)/'
