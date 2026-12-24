// SCHEMA-029. The conditional value is `z`. It is `x` only where the condition holds.
law false_choice(@Type T, @Prop P, bool c, T x, T y, T z)
    expects (p : P, d : P ==> (holds(c) ? x : y) == z)
    proves (x == z);
