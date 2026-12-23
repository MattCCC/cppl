// GRAMMAR.md 3.1, `carrier`: the value type of a map is a scalar. The Law names a premise, so it
// is checked as a mathematical declaration. Accepted as `@Map<@Z, @N> f`.
law keyed(@Map<@Z, @Seq<@Z>> f, @Z k) expects (h : contains(f, k)) proves (contains(f, k));
