// SPEC.md SCHEMA-018: a Law reaches each auxiliary declaration. The one Law
// here is read as C++ (SCHEMA-008) and names no definition.
// Accepted as `proves (twice(a) == a + a)`.
@def twice(@N n) : @N = n + n;
law zero(@N a) proves (a + @N(0) == a);
