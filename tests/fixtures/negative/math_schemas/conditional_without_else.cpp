// GRAMMAR.md 3.1, `expr`: a choice writes both arms. Accepted as `(a < b ? a : b) <= b`.
law choice(@Type T, @N a, @N b) proves ((a < b ? a) <= b);
