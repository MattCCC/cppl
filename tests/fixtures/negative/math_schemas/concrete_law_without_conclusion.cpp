// GRAMMAR.md 3.1, `concrete-law`: a Law states one `proves` clause.
// Accepted with `proves (@Z(a) < @Z(b))` after the premise.
law ordered(@N a, @N b) expects (a < b);
