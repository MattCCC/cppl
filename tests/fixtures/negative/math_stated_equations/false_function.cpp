// SCHEMA-029. The premise states the equation of `f`, not of `g`.
law false_function(@Type T, @Fn<T, T> f, @Fn<T, T> g, @Prop P, T a, T b)
    expects (p : P, d : P ==> f(b) == f(a))
    proves (g(b) == g(a));
