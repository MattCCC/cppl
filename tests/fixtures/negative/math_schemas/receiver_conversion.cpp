// GRAMMAR.md 3.1, `receiver`: `@N(e)` and `@Z(e)` are atoms and take no postfix operator.
// Accepted as `@Z(n) == @Z(n)`.
law converted(@Type T, @N n) proves (@Z(n).value == @Z(n));
