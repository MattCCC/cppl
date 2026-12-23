// SPEC: SPECEXPR-009
// Refused: each Law and each proof would state its right operand alone, and be
// proven, while the left one is false.

law plain(int a, int b)
    proves (a < b, a == a);

law enclosed(int a, int b)
    proves ((a < b, a == a));

proof written(int a, int b)
    proves (a < b, b == b)
{
    refl;
}

proof doubled(int a, int b)
    proves ((a < b, b == b))
{
    refl;
}

law mathematical(@Z a, @Z b)
    expects (a == b)
    proves (a == @Z(0), b == a);

law mathematical_enclosed(@Z a, @Z b)
    expects (a == b)
    proves ((a == @Z(0), b == a));

int main() {
    return 0;
}
