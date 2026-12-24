// SCHEMA-018. The names of mathematical declarations are distinct in the whole
// unit, in different namespaces too.
namespace first {
@def doubled(@N x) : @N = x + x;
law doubled_first(@Type T, @N x)
    proves (doubled(x) == x + x);
}
namespace second {
@def doubled(@N x) : @N = x + x + x;
law doubled_second(@Type T, @N x)
    proves (doubled(x) == x + x + x);
}
