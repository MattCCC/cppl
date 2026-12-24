// SCHEMA-018. A parameter has the name of a definition of the unit, which
// stands in a namespace that the Law does not stand in.
namespace geometry {
@def doubled(@N x) : @N = x + x;
law doubled_here(@Type T, @N x)
    proves (doubled(x) == x + x);
}

law binder(@Type T, T doubled)
    proves (doubled == doubled);
