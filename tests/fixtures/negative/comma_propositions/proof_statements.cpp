// SPEC: SPECEXPR-009
// Refused: what a proof assumes or binds would be the right operand alone.

law assumed(int a, int b)
    expects (b == 0)
    proves (b == 0)
{
    assume h : a == 1, b == 0;
    exact h;
}

law assumed_enclosed(int a, int b)
    expects (b == 0)
    proves (b == 0)
{
    assume h : (a == 1, b == 0);
    exact h;
}

law bound(int a, int b)
    proves (b == b)
{
    let h : a == b, b == b = {
        refl;
    }
    exact h;
}

law bound_enclosed(int a, int b)
    proves (b == b)
{
    let h : (a == b, b == b) = {
        refl;
    }
    exact h;
}

int main() {
    return 0;
}
