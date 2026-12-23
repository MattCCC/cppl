// SCHEMA-097. An existential claim beside the quantified fact that no term
// witnesses: nothing is below `k` when `k` is zero.
law false_witness(@Fn<@N, @Prop> P, @N k)
    expects (a : forall(@N j){j < k ==> P(j)})
    proves (exists(@N m){m < k});
