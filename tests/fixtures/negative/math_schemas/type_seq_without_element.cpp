// GRAMMAR.md 3.1, `type-keyword`: `@Seq` takes its element type. Accepted as `@Seq<T> s`.
law sequence(@Type T, @Seq s) proves (size(s) == size(s));
