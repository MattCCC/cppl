// GRAMMAR.md 3.1, `disjunction`: an operand follows `||`. Accepted as `P || Q`.
law either(@Prop P, @Prop Q) expects (p : P) proves (P || );
