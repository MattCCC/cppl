// SPEC.md SCHEMA-018: a Law reaches each auxiliary declaration. The type of
// `whole` is one that only typed Laws state, and that is not what is wrong.
// Accepted where the Law concludes `fst(whole(a)) == a`.
@def whole(@Z n) : @Sigma(@Z k){@N} = pair(n, @N(0));
law same(@Z a) expects (h : a == a) proves (a == a);
