// SPEC: TRUSTED-009. Both declarations are explicit trusted Laws.
trusted law shared(unsigned* p)
    proves (writable(p));

trusted law shared(unsigned x)
    proves (x == x);

proof use(unsigned x)
    proves (x == x)
{
    exact shared(x);
}

int main() {
    return 0;
}
