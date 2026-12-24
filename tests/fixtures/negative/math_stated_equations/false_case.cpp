// SCHEMA-029. The premise states one of two equations, not the first.
law false_case(@Type T, @Fn<T, T> f, T a, T b, T c)
    expects (d : f(b) == f(a) || f(c) == f(a))
    proves (f(b) == f(a));
