// SCOPE-001. The definition stands in a namespace within the one of the Law.
namespace geometry {
namespace plane {
@def doubled(@N x) : @N = x + x;
law doubled_here(@Type T, @N x)
    proves (doubled(x) == x + x);
}

law beside(@Type T, @N x)
    proves (doubled(x) == x + x);
}
