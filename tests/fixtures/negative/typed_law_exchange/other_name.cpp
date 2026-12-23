// SCHEMA-100. No Law of provider.cpp has this name, and the interface holds the
// claims of a Law under the name of that Law.
@def below(@Fn<@N, @Prop> P, @N m) : @Prop = forall(@N i) { i < m ==> P(i) };

law course_of_values(@Fn<@N, @Prop> P, @N n)
    expects (step : forall(@N k){below(P, k) ==> P(k)})
    proves (P(n));
