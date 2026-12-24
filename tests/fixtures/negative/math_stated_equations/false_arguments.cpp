// SCHEMA-029. Equal values of a function are no equal arguments.
law false_arguments(@Type T, @Fn<T, T> f, @Prop P, T a, T b)
    expects (p : P, d : P ==> f(b) == f(a))
    proves (b == a);
