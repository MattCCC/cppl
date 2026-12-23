// GRAMMAR.md 3.1, `sequence-element`: a sequence holds scalars or sequences. The Law names a
// premise, so it is checked as a mathematical declaration. Accepted as `@Seq<@Seq<@Z>> s`.
law nested(@Seq<@Set<@Z>> s) expects (h : size(s) == size(s)) proves (size(s) == size(s));
