// SCHEMA-098. A directive that preprocessing leaves in the text stands in the
// cited Law, whose statement is then read as concrete alone.
law square_nonneg(@Z a)
#pragma clang diagnostic ignored "-Wunused"
    proves (a * a >= 0);

law directive_law(@Type T, @Fn<T, @Z> f, T x)
    proves (f(x) * f(x) >= @Z(0))
{
    exact square_nonneg(f(x));
}
