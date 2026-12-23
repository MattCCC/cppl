// GRAMMAR.md 3.1, `type-keyword`: the result of `@Pi` is a type.
// Accepted as `@Pi(@N k, @Sized<@Z,k> s){@N} g`.
law mapped(@Pi(@N k, @Sized<@Z,k> s){k + k} g) proves (true);
