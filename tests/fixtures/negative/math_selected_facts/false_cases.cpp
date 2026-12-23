// SCHEMA-097. A false claim about a match beside the quantified fact: neither
// case gives `i < k`.
@inductive Count {
    Zero;
    Succ(Count);
}

law false_cases(@Fn<@N, @Prop> P, Count c, @N i, @N k)
    expects (a : forall(@N j){j < k ==> P(j)}, b : i < k + @N(1))
    proves (match(c){Zero => i, Succ(p) => i} < k);
