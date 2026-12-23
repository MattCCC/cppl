// SCHEMA-100. The Law reads as in provider.cpp, but the definition it uses has
// another body, with which the Law is false: the step is then trivial.
@def below(@Fn<@N, @Prop> P, @N m) : @Prop = forall(@N i) { i <= m ==> P(i) };

law strong(@Fn<@N, @Prop> P, @N n)
    expects (step : forall(@N k){below(P, k) ==> P(k)})
    proves (P(n));
