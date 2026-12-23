// A numerator tells equal fractions apart. The Law before the lift has the statement of its claim and
// is false, so the unit is refused at that Law: a claim that rests on an unproven Law is not proven
// (SPEC.md SCHEMA-073, SCHEMA-087, SCHEMA-096). Accepted twin: fixtures/typed_quotient_rational.cpp.

@quotient Difference(@Sigma(@Z n){@Z} p, @Sigma(@Z n){@Z} q) = fst(p) + snd(q) == fst(q) + snd(p);

law sameNumerator(@Sigma(@Z n){@Z} p, @Sigma(@Z n){@Z} q)
    expects (h : fst(p) + snd(q) == fst(q) + snd(p))
    proves (fst(p) == fst(q));

@lift numerator(Difference p) : @Z = fst(p);

law leak(Difference a, Difference b) expects (h : a == b) proves (numerator(a) == numerator(b))
{
    exact numeratorIndependent(a, b);
}

int main() {
    return 0;
}
