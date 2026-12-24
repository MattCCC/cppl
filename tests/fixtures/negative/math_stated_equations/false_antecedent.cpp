// SCHEMA-029. The equation is the condition of the premise: nothing gives it.
law false_antecedent(@Type T, @Fn<T, T> f, @Prop P, T a, T b)
    expects (d : f(b) == f(a) ==> P, p : P)
    proves (f(b) == f(a));
