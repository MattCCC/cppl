// SCHEMA-098. A trusted Law is an assumption, and no mathematical Law rests on
// one.
trusted law square_nonneg(@Z a)
    proves (a * a >= 0);

law trusted_law(@Type T, @Fn<T, @Z> f, T x)
    proves (f(x) * f(x) >= @Z(0))
{
    exact square_nonneg(f(x));
}
