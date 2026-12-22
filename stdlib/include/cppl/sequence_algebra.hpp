// Laws of the sequence constructions concat, update, reverse and transform
// (SPEC.md SCHEMA-076, SCHEMA-085, CXXTYPE-015, CXXTYPE-016). A construction
// is observed only through size, reads and extensional equality, so each
// Law is a statement about those observations, proven once for every
// element type. Reads stay partial: a read Law owes its bound. All of it
// erases.
#pragma once

law concat_size(@Type T, @Seq<T> s, @Seq<T> t)
    proves (size(concat(s, t)) == size(s) + size(t));
law update_size(@Type T, @Seq<T> s, @N i, T v)
    proves (size(update(s, i, v)) == size(s));
law reverse_size(@Type T, @Seq<T> s)
    proves (size(reverse(s)) == size(s));
law transform_size(@Type A, @Type B, @Seq<A> s, @Fn<A, B> f)
    proves (size(transform(s, f)) == size(s));
law concat_size_associative(@Type T, @Seq<T> s, @Seq<T> t, @Seq<T> u)
    proves (size(concat(concat(s, t), u)) == size(concat(s, concat(t, u))));

law update_read_same(@Type T, @Seq<T> s, @N i, T v)
    expects (h : i < size(s))
    proves (update(s, i, v)[i] == v);
law update_read_other(@Type T, @Seq<T> s, @N i, @N j, T v)
    expects (h : j < size(s), d : i != j)
    proves (update(s, i, v)[j] == s[j]);
law update_twice(@Type T, @Seq<T> s, @N i, T v, T w)
    proves (update(update(s, i, v), i, w) == update(s, i, w));
law update_own_read(@Type T, @Seq<T> s, @N i)
    expects (h : i < size(s))
    proves (update(s, i, s[i]) == s);

law reverse_involutive(@Type T, @Seq<T> s)
    proves (reverse(reverse(s)) == s)
{
    let e : forall(@N i){i < size(s) ==> natSub(size(s), natSub(size(s), i + @N(1)) + @N(1)) == i} = {
    }
}

law transform_read(@Type A, @Type B, @Seq<A> s, @Fn<A, B> f, @N i)
    expects (h : i < size(s))
    proves (transform(s, f)[i] == f(s[i]));
law transform_concat(@Type A, @Type B, @Seq<A> s, @Seq<A> t, @Fn<A, B> f)
    proves (transform(concat(s, t), f) == concat(transform(s, f), transform(t, f)));
law transform_reverse(@Type A, @Type B, @Seq<A> s, @Fn<A, B> f)
    proves (transform(reverse(s), f) == reverse(transform(s, f)));
law transform_update(@Type A, @Type B, @Seq<A> s, @Fn<A, B> f, @N i, A v)
    proves (transform(update(s, i, v), f) == update(transform(s, f), i, f(v)));
law transform_all(@Type A, @Type B, @Seq<A> s, @Fn<A, B> f, @Fn<B, @Prop> p)
    expects (a : forall(@N i){i < size(s) ==> p(f(s[i]))})
    proves (forall(@N i){i < size(transform(s, f)) ==> p(transform(s, f)[i])});
