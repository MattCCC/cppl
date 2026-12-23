// SCHEMA-097. A false arithmetic claim beside a quantified fact about an
// abstract predicate: `i < k + 1` does not give `i < k`.
law false_beside(@Fn<@N, @Prop> P, @N i, @N k)
    expects (a : forall(@N j){j < k ==> P(j)}, b : i < k + @N(1))
    proves (i < k);
