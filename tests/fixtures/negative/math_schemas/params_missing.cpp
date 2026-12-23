// GRAMMAR.md 3.1, `params`: a declaration writes its parameter list in parentheses, also when it
// has no parameter. Accepted as `@def zero() : @N = @N(0);`.
@def zero : @N = @N(0);
law nothing() proves (zero() == @N(0));
