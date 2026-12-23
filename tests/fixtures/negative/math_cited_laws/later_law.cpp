// SCHEMA-098, SCHEMA-018. The Law that the body names is stated after it.
law later_law(@Type T, @Fn<T, @Z> f, T x)
    proves (f(x) * f(x) >= @Z(0))
{
    exact square_nonneg(f(x));
}

law square_nonneg(@Z a)
    proves (a * a >= 0);
