// SCHEMA-097. A claim that a binding leaves to the automation is false beside
// the quantified fact: `i < k + 1` does not give `i < k`.
law false_binding(@Fn<@N, @Prop> P, @N i, @N k)
    expects (a : forall(@N j){j < k ==> P(j)}, b : i < k + @N(1))
    proves (P(i))
{
    let c : i < k = {
    }
    exact a(i);
}
