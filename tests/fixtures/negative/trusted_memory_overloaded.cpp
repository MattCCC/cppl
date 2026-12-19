// SPEC: TRUSTED-009. Two memory assumptions retain distinct identities.
trusted law shared(unsigned* p)
    proves (readable(p));

trusted law shared(int* p)
    proves (writable(p));

proof use(unsigned x)
    proves (x == x)
{
    exact shared(x);
}

int main() {
    return 0;
}
