// GRAMMAR.md 3.1, `type-keyword`: `@Sigma` binds one first component.
// Accepted as `@Sigma(@N n){@Sized<@Z,n>} p`.
law paired(@Sigma(@N n, @N m){@Sized<@Z,n>} p) proves (size(snd(p)) == fst(p));
