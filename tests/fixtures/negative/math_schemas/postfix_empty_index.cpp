// GRAMMAR.md 3.1, `postfix`: an index operation writes at least one index.
// Accepted as `s[i] == s[i]`.
law first(@Seq<@Z> s, @N i) expects (h : i < size(s)) proves (s[] == s[i]);
