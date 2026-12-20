// SPEC: MEM-003, DEFINEDBEHAVIOR-008, VERIFIED-043
verified unsigned wrong_region(unsigned* p, unsigned* q)
    expects (readable(q) && p != nullptr)
    ensures (result == result)
{
    return *(p + 0);
}

int main() {
    return 0;
}
