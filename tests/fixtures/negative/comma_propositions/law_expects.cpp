// SPEC: SPECEXPR-009
// Refused: each premise would be the right operand alone. The premises of a
// mathematical Law are separated by commas (SCHEMA-015); the first two Laws are
// stated in C++, where the comma is an operator, and so it is in the others
// inside parentheses of its own.

law plain(int a, int b, int c)
    expects (a < b, b < c)
    proves (b < c);

law enclosed(int a, int b, int c)
    expects ((a < b, b < c))
    proves (b < c);

law mathematical(@Z a, @Z b)
    expects ((a == @Z(0), b == a))
    proves (b == a);

law of_booleans(bool a, bool b)
    expects ((a, b))
    proves (b);

int main() {
    return 0;
}
