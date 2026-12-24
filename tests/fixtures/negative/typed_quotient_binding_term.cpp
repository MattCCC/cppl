// A fact about quotient values closes the goal at the term where it is the goal and at no other (SPEC.md
// SCHEMA-074, SCHEMA-086, SCHEMA-091). Accepted twin: the Law `lifted` of typed_quotient_bindings.cpp.

@quotient Shift(@Z x, @Z y) = forall(@N k){x + toInt(k) == y + toInt(k)};
@lift amount(Shift a) : @Z = a;
@lift raised(Shift a) : Shift = a + @Z(1);

law wrong(Shift q, @Fn<@Z, @Prop> P)
    expects (h : forall(Shift x){P(amount(x))})
    proves (P(amount(raised(raised(q)))))
{
    exact h(raised(q));
}

int main() {
    return 0;
}
