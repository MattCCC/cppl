// SCHEMA-098. Two Laws of the unit have the cited name.
namespace squares {
law nonneg(@Z a)
    proves (a * a >= 0);
}

namespace cubes {
law nonneg(@Z a)
    expects (a >= 0)
    proves (a * a * a >= 0);
}

law repeated_law(@Type T, @Fn<T, @Z> f, T x)
    proves (f(x) * f(x) >= @Z(0))
{
    exact nonneg(f(x));
}
