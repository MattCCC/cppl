// GRAMMAR.md 3.1, `type-keyword`: `@Sized` takes an element type and a length.
// Accepted as `@Sized<@Z, k> z`.
law sized(@N k, @Sized<@Z> z) proves (size(z) == k);
