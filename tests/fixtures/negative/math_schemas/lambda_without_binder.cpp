// GRAMMAR.md 3.1, `atom`: a lambda binds at least one parameter.
// Accepted as `lambda (T z){ f(z) }`.
@def apply(@Type T, @Fn<T,T> g, T x) : T = g(x);
law atoms(@Type T, @Fn<T,T> f, T x) proves (apply(T, lambda (){ f(x) }, x) == f(x));
