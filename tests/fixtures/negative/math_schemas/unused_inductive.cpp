// SPEC.md SCHEMA-018: a Law reaches each auxiliary declaration.
// Accepted where the last Law is one over `Light`.
law first(@N n) expects (h : n == n) proves (n == n);
@inductive Light { Stop; Go; }
law last(@N n) expects (h : n == n) proves (n == n);
