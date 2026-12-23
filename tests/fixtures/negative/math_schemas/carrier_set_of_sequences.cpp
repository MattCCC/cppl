// GRAMMAR.md 3.1, `carrier`: a set holds scalars. The Law names a premise, so it is checked as a
// mathematical declaration. Accepted as `@Set<@Z> s`.
law same(@Set<@Seq<@Z>> s) expects (h : s == s) proves (s == s);
