// SCHEMA-098. The cited Law is true, but it does not give the claim: the square
// is not negative, which says nothing about the value.
law square_nonneg(@Z a)
    proves (a * a >= 0);

law false_use(@Type T, @Fn<T, @Z> f, T x)
    proves (f(x) >= @Z(0))
{
    let e = square_nonneg(f(x));
}
