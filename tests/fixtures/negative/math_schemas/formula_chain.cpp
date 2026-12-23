// GRAMMAR.md 3.1, `formula`: relations do not chain in a concrete Law either; `a < b < c`
// compares the truth of `a < b` with `c`. Accepted as `a < b && b < c`.
law chain(@Z a, @Z b, @Z c) expects (a < b) expects (b < c) proves (a < b < c);
