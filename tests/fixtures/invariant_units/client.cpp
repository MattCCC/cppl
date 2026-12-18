// SPEC: CONTRACT-005, CONTRACT-016, TUBOUND-003
verified unsigned adjust(unsigned& n)
    expects (n > 0u && n <= 8u)
    ensures (result == 2u && n <= 8u);

verified unsigned client()
    ensures (result <= 8u)
{
    unsigned v = 3u;
    adjust(v);
    return v;
}

int main() {
    return client() == 2u ? 0 : 1;
}
