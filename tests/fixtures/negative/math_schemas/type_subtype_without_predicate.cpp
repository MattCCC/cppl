// GRAMMAR.md 3.1, `type-keyword`: `@Subtype` states its predicate in braces.
// Accepted as `@Subtype(@N k){k < @N(3)} q`.
law refined(@Subtype(@N k) q) proves (value(q) < @N(3));
