// SCHEMA-098, PROOF-016. The premise of the cited Law does not hold at the
// arguments: `y` is any integer.
law half(@Z a, @Z b)
    expects (a + a == b)
    proves (b - a == a);

law unowed_premise(@Type T, @Fn<T, @Z> f, T x, @Z y)
    proves (y - f(x) == f(x))
{
    let e = half(f(x), y);
}
