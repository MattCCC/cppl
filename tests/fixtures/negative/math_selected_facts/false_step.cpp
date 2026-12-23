// SCHEMA-097. An induction whose step is false: the recurrence adds two, and
// the claim needs three.
law false_step(@Fn<@N, @N> s, @N n)
    expects (z : s(@N(0)) == @N(0), st : forall(@N k){s(k + @N(1)) == s(k) + @N(2)})
    proves (s(n) == @N(3) * n)
{
    induction n;
}
