// SCHEMA-100. The Law of provider.cpp over the integers, where it is false.
@def below(@Fn<@Z, @Prop> P, @Z m) : @Prop = forall(@Z i) { i < m ==> P(i) };

law strong(@Fn<@Z, @Prop> P, @Z n)
    expects (step : forall(@Z k){below(P, k) ==> P(k)})
    proves (P(n));
