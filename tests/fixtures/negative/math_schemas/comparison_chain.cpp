// GRAMMAR.md 3.1, `comparison`: relations do not chain; `a < b < c` compares the proposition
// `a < b` with `c`. Accepted as `a < b && b < c`.
law chain(@Type T, @N a, @N b, @N c) expects (p : a < b, q : b < c) proves (a < b < c);
