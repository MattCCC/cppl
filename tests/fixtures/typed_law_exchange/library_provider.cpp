// SCHEMA-100. The Laws of the headers have more evidence than an interface
// records. The Law of this file is recorded nevertheless, with the claims of
// the header that its proof names.
#include <cppl/math/integer_division.hpp>
#include <cppl/math/unsigned.hpp>
// The Laws of this header come last. There is no room for all of them.
#include <cppl/algebra.hpp>

law solutions_agree(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> inv, T a, T b, T x, T y)
    expects (g : group(T, f, e, inv), h : f(a, x) == b, k : f(a, y) == b)
    proves (x == y)
{
    let same : f(a, x) == f(a, y) = {
    }
    exact group_cancel_left(T, f, e, inv, a, x, y);
}
