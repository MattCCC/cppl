// GRAMMAR.md 3.1, `concrete-law`: every `expects` clause stands before the `proves` clause.
// Accepted as `expects (a < b) proves (@Z(a) < @Z(b))`.
law ordered(@N a, @N b) proves (@Z(a) < @Z(b)) expects (a < b);
