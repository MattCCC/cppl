// SPEC: TERMINATION-005, TERMINATION-007, CXXTYPE-012
verified unsigned stalled(unsigned n, unsigned k)
    ensures (result == 0u)
    decreases (@N(n), @N(k))
{
    if (k == 0u)
        return 0u;
    return stalled(n, k);
}
int main() {
    return 0;
}
