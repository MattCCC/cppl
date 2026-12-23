// SCHEMA-097. The binder and the antecedent of the goal are introduced, and
// the claim that remains is false at `i == k`.
law false_bound(@Fn<@N, @Prop> P, @N k)
    expects (a : forall(@N j){j < k ==> P(j)})
    proves (forall(@N i){i < k + @N(1) ==> i < k});
