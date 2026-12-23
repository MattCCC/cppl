// SPEC: SPECEXPR-009
// Refused: the body of a quantifier is one proposition, wherever the quantifier
// stands: whole, as an operand, inside another one and under `!`.

type Below(unsigned n) = unsigned where (self < n);

law universal(int a)
    proves (forall (int i) { i == a, i == i });

law existential(int a)
    proves (exists (int i) { (i < i, i == a) });

law operand(int a)
    proves (a == a && forall (int i) { i == a, i == i });

law nested(int a)
    proves (forall (int i) { exists (int j) { (j < j, j == i) } });

law negated(int a)
    proves (!exists (int i) { i == a, i < i });

law indexed(unsigned n)
    proves (forall (Below<n> i) { i > n, i == i });

int main() {
    return 0;
}
