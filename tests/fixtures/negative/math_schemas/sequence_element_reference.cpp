// GRAMMAR.md 3.1, `sequence-element`: an element is a scalar or a sequence, never a reference.
// Accepted as `@Seq<@Z> s`.
law listed(@Seq<@Z&> s) proves (size(s) == size(s));
