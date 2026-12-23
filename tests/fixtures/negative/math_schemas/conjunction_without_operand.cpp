// GRAMMAR.md 3.1, `conjunction`: an operand follows `&&`. Accepted as `P && Q`.
law both(@Prop P, @Prop Q) expects (p : P, q : Q) proves (P && );
