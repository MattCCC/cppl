// SCHEMA-029. The equivalence with `P` gives the equation only with `P`.
law false_converse(@Type T, @Prop P, @Fn<T, T> f, T a, T b)
    expects (d : P <==> f(b) == f(a))
    proves (f(b) == f(a));
