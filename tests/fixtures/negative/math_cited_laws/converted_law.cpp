// SCHEMA-098, SCHEMA-032. The cited Law converts an integer to `@N`, which no
// typed Law states.
law converted(@Z a)
    expects (a >= 0)
    proves (@Z(@N(a)) == a);

law converted_law(@Type T, @Fn<T, @Z> f, T x)
    expects (h : f(x) >= @Z(0))
    proves (f(x) >= @Z(0))
{
    let e = converted(f(x));
}
