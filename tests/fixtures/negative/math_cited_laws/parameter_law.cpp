// SCHEMA-098. The cited Law is stated over a C++ type, whose arithmetic wraps.
law sum_commutes(unsigned a, unsigned b)
    proves (a + b == b + a);

law parameter_law(@Type T, @Fn<T, @Z> f, T x, T y)
    proves (f(x) + f(y) == f(y) + f(x))
{
    exact sum_commutes(f(x), f(y));
}
