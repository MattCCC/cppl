// GRAMMAR.md 3.1, `type-keyword`: `@Fn` takes at least one argument type and a result type.
// Accepted as `@Fn<T, T> f`.
law applied(@Type T, @Fn<T> f, T x) proves (f(x) == f(x));
