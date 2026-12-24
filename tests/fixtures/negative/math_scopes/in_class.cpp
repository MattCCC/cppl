// SCOPE-002. A mathematical declaration stands at namespace scope, and a class
// in a namespace is another scope.
namespace geometry {
struct Holder {
    @def counted(@N x) : @N = x + @N(1);
};
}
law in_class(@Type T, T a)
    proves (a == a);
