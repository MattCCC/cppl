// SCOPE-001. The proof of a Law over naturals, one application of an earlier
// Law, names a definition of a namespace that the Law does not stand in.
namespace geometry {
@def doubled(@N x) : @N = x + x;
}

law embedded_sum(@N x, @N y)
    proves (toInt(x + y) == toInt(x) + toInt(y));
law scalar_proof(@N x, @N y)
    proves (toInt(x + x + y) == toInt(x + x) + toInt(y))
{
    exact embedded_sum(doubled(x), y);
}
