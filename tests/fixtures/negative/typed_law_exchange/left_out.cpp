// SCHEMA-100. A Law of a header that library_provider.cpp includes. The
// interface of that unit has no room for it.
@def is_group(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> inv)
    : @Prop = (forall(T a, T b, T c) { f(f(a, b), c) == f(a, f(b, c)) } &&
               forall(T a) { f(e, a) == a && f(a, e) == a }) &&
              forall(T a) { f(inv(a), a) == e && f(a, inv(a)) == e };

law group_cancel_right(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> inv, T a, T b, T c)
    expects (g : is_group(T, f, e, inv), h : f(b, a) == f(c, a))
    proves (b == c);
