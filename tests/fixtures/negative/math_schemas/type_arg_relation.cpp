// GRAMMAR.md 3.1, `type-arg`: an argument of a structure is a type, a numeral or a sum.
// Accepted as `@Instance<Box<T>> b`.
@structure Box(@Type T) { T e; }
law held(@Type T, @Instance<Box<T == T>> b) proves (b.e == b.e);
