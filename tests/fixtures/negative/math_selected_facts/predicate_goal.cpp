// SCHEMA-097. The selection states scalar facts only: a goal about the
// predicate that needs a scalar step first is not proven by it. Written with
// that step, `let c : i < k = { } exact a(i);`, the Law is proven.
law predicate_goal(@Fn<@N, @Prop> P, @N i, @N k)
    expects (a : forall(@N j){j < k ==> P(j)}, b : i + @N(1) < k)
    proves (P(i));
