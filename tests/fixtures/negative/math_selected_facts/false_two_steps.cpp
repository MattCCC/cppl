// SCHEMA-097. The instances of the recurrence at the variable in scope and at
// zero add four, and the claim needs five.
law false_two_steps(@Fn<@Z, @Z> g, @Z a)
    expects (st : forall(@Z x){g(x + @Z(1)) == g(x) + @Z(2)})
    proves (g(a + @Z(1)) + g(@Z(1)) == g(a) + g(@Z(0)) + @Z(5));
