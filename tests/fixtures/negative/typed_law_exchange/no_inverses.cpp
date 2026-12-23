// SCHEMA-100. The Law of library_provider.cpp for a definition of a group that
// states nothing about `inv`. In a monoid an equation may have two solutions.
@def is_group(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> inv)
    : @Prop = forall(T a, T b, T c) { f(f(a, b), c) == f(a, f(b, c)) } &&
              forall(T a) { f(e, a) == a && f(a, e) == a };

law solutions_agree(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> inv, T a, T b, T x, T y)
    expects (g : is_group(T, f, e, inv), h : f(a, x) == b, k : f(a, y) == b)
    proves (x == y);
