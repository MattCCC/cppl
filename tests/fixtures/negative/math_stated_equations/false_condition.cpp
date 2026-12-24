// SCHEMA-029. The condition of the equation is not established.
law false_condition(@Type T, @Fn<T, T> f, @Prop P, T a, T b)
    expects (d : P ==> f(b) == f(a))
    proves (f(b) == f(a));
