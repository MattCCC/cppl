// SPEC: DEFINEDBEHAVIOR-007, MEM-003
verified unsigned before_region(unsigned* p)
    expects (readable(p, 2u))
    ensures (result == result)
{
    return *(p - 1);
}

int main() {
    return 0;
}
