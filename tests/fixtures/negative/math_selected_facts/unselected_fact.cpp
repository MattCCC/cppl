// SCHEMA-097. A fact that the selection leaves out proves nothing in the claim
// over the selection: whether `P(i)` holds decides this claim, and no selected
// fact says so.
law unselected_fact(@Fn<@N, @Prop> P, @N i, @N k)
    expects (a : forall(@N j){P(j) ==> j < k}, b : i < k + @N(1))
    proves (i < k);
