// SCHEMA-073. The goal is the conclusion of the fact without its condition.
law false_strengthened(@Type T, @Fn<T, T> f, @Prop P, T a, T b)
    expects (d : P ==> f(b) == f(a))
    proves (f(b) == f(a))
{
    exact d;
}
