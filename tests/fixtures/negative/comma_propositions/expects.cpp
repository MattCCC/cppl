// SPEC: SPECEXPR-009
// Refused: each precondition would be the right operand alone, so a call whose
// left operand is false would keep it.

verified int first(int a, int b, int c)
    expects (a < b, b < c)
    ensures (result == c)
{
    return c;
}

verified int enclosed(int a, int b, int c)
    expects ((a < b, b < c))
    ensures (result == c)
{
    return c;
}

verified int several(int a, int b, int c)
    expects (a < b, b < c, a < c)
    ensures (result == c)
{
    return c;
}

int main() {
    return first(1, 0, 2) == 2 && enclosed(1, 0, 2) == 2 && several(1, 2, 3) == 3 ? 0 : 1;
}
