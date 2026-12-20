// SPEC: TRUSTED-010. The evidence argument list cannot end in a comma.
trusted law window(unsigned* p)
    proves (readable(p));

verified unsigned read_first(unsigned* p)
    ensures (result <= 255u)
{
    readable(p) by window(p,);
    return *p & 255u;
}

int main() {
    return 0;
}
