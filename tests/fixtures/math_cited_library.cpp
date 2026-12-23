// SCHEMA-098. Laws of the rendered library are concrete Laws. Bodies of
// mathematical Laws cite them at values that no concrete Law has: a value of a
// function parameter, the read of a sequence and a size.
#include <cppl/math/boolean.hpp>
#include <cppl/math/integers.hpp>
#include <cppl/math/naturals.hpp>
#include <cppl/math/order.hpp>

law image_square_nonneg(@Type T, @Fn<T, @Z> f, T x)
    proves (@Z(0) <= f(x) * f(x))
{
    exact math_Z_square_nonneg(f(x));
}

// The absolute value of a product, in which the library divides cases.
law read_magnitude(@Seq<@Z> s, @N i, @Z m)
    expects (h : i < size(s), p : at(s, i) < @Z(0), q : @Z(0) <= m)
    proves (@Z(0) <= (@Z(0) - at(s, i)) * m)
{
    let e = math_Z_abs_mul(at(s, i), m);
}

// `-` on `@N` is partial in the library, with the premise that this one owes.
law size_split(@Type T, @Seq<T> s, @N n)
    expects (h : n <= size(s))
    proves (natSub(size(s), n) + n == size(s))
{
    exact math_Nat_sub_add(n, size(s));
}

law neither_image(@Type T, @Fn<T, bool> f, T x, T y)
    expects (h : !(holds(f(x)) || holds(f(y))))
    proves (!holds(f(x)) && !holds(f(y)))
{
    let e = math_Bool_negb_orb(f(x), f(y));
}
