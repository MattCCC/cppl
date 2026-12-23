// GRAMMAR.md 3.1, `type-keyword`: `@Map` takes a key type and a value type.
// Accepted as `@Map<@N, @Z> f`.
law keyed(@Type T, @Map<@N> f) proves (true);
