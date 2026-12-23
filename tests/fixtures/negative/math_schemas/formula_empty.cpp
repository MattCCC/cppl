// GRAMMAR.md 3.1, `formula`: a clause states an expression.
// Accepted as `proves (@Z(a) < @Z(b))`.
law ordered(@N a, @N b) expects (a < b) proves ();
