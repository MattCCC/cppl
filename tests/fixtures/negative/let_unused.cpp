// A let establishes a fact the proof never uses, and the goal stays open to reflexivity (RFC 0024). Accepted twin: fixtures/proof_let.cpp.

pure unsigned identity(unsigned x) {
    return x;
}

law identity_at_zero(unsigned x)
    expects (x == 0u)
    proves (identity(x) == 0u);

proof identity_at_zero_holds(unsigned x)
    proves (identity_at_zero(x))
{
    assume h : x == 0u;
    rewrite h;
    refl;
}

law twice_at_zero(unsigned x)
    expects (x == 0u)
    proves (identity(identity(x)) == 0u);

proof twice_at_zero_holds(unsigned x)
    proves (twice_at_zero(x))
{
    assume h : x == 0u;
    let z : identity(x) == 0u = { apply identity_at_zero_holds(x); exact h; }
    refl;
}

int main() {
    return 0;
}
