// SCOPE-001. The statement names a definition of a namespace that the Law does
// not stand in.
namespace geometry {
@def doubled(@N x) : @N = x + x;
law doubled_here(@Type T, @N x)
    proves (doubled(x) == x + x);
}

law statement(@Type T, @N x)
    proves (doubled(x) == x + x);
