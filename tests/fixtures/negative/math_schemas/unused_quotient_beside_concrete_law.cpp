// SPEC.md SCHEMA-018: a Law reaches each auxiliary declaration. The one Law
// here is read as C++ (SCHEMA-008), so it is not over the quotient either.
// Accepted with `law same(Level a) expects (h : a == a) proves (a == a);`.
@quotient Level(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y) = snd(x) == snd(y);
law zero(@N a) proves (a + @N(0) == a);
