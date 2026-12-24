// SCHEMA-073. The fact states another proposition than the goal.
law false_citation(@Type T, @Fn<T, T> f, @Fn<T, @Prop> P, T b)
    expects (d : forall(T x){P(x) ==> f(x) == f(b)})
    proves (forall(T x){f(x) == f(b)})
{
    exact d;
}
