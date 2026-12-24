// SCHEMA-029. An antecedent is in force for its own conclusion, not for the
// other conjunct of the goal.
law false_beside(@Type T, @Fn<T, T> f, @Prop P, T a, T b)
    proves ((f(b) == f(a) ==> f(a) == f(b)) && f(b) == f(a));
