// SCHEMA-097. The instances of a quantified fact are those at the variables
// in scope and at zero: this claim needs `st` at `k + 1`, which is neither.
// Written `exact st(k + @N(1));`, the Law is proven.
law outside_instances(@Fn<@N, @N> s, @Fn<@N, @Prop> P, @N k)
    expects (st : forall(@N q){s(q) <= s(q + @N(1))}, c : forall(@N j){j < k ==> P(j)})
    proves (s(k + @N(1)) <= s(k + @N(1) + @N(1)));
