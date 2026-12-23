// SCHEMA-098. The cited Law is false, so its statement has no proof as a
// mathematical Law either.
law square_same(@Z a)
    proves (a * a == a);

law false_law(@Type T, @Fn<T, @Z> f, T x)
    proves (f(x) * f(x) == f(x))
{
    exact square_same(f(x));
}
