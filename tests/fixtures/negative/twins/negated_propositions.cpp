// The refused twin of fixtures/negated_propositions.cpp: without the premise
// that the two are not equal, `x <= y` leaves them equal (SPEC.md 7.8, B.4).

law distinct(unsigned x, unsigned y)
    expects (x < y)
    proves (!Eq<unsigned>(x, y));

law strictly_below(unsigned x, unsigned y)
    expects (x <= y)
    proves (x < y);

int main() {
    return 0;
}
