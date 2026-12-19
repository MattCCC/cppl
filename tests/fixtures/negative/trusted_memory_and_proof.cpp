// SPEC: TRUSTED-009. The proof's type cannot break an evidence-name tie.
trusted law shared(unsigned* p)
    proves (readable(p));

proof shared(unsigned x)
    proves (x == x)
{
    refl;
}

proof use(unsigned x)
    proves (x == x)
{
    exact shared(x);
}

int main() {
    return 0;
}
