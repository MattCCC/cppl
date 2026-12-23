// GRAMMAR.md 3.1, `arg`: an argument follows every comma of a call. Accepted as `op(x, x)`.
law applied(@Type T, @Fn<T, T, T> op, T x) proves (op(x, ) == op(x, x));
