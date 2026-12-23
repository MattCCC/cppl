// GRAMMAR.md 3.1, `atom`: a match has at least one arm.
// Accepted as `match (c){ Red => Blue, Blue => Red }`.
@inductive Color { Red; Blue; }
@def flip(Color c) : Color = match (c){ };
law arms(Color c) proves (flip(flip(c)) == c);
