// SPEC.md SCHEMA-018: a Law reaches each auxiliary declaration. `twice` and
// `fourfold` are two that none does, and nothing names the second of them.
// Accepted where the Law concludes `fourfold(n) == fourfold(n)`.
@def twice(@N n) : @N = n + n;
@def fourfold(@N n) : @N = twice(twice(n));
law same(@N n) expects (h : n == n) proves (n == n);
