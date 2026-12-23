// GRAMMAR.md 3.1, `atom`: the body of a family is a type.
// Accepted as `family (@N k){ @Sized<@N,k> }`.
@def first(@Family<@N> F, @N n, F(n) v) : F(n) = v;
law families(@N n, @Sized<@N,n> s) proves (first(family (@N k){ k + k }, n, s) == s);
