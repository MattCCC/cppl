// SCOPE-001. Only the written proof names a definition of a namespace that the
// Law does not stand in.
namespace geometry {
@def doubled(@N x) : @N = x + x;
law doubled_here(@Type T, @N x)
    proves (doubled(x) == x + x);
}

law proof_body(@Fn<@N, @Prop> p, @N x)
    expects (h : forall (@N y) { p(y) })
    proves (p(x + x))
{
    exact h(doubled(x));
}
