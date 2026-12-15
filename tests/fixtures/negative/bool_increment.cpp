// SPEC: ARITH-013, EXPR-018
verified bool raised(bool f)
    ensures (result)
{
    ++f;
    return f;
}

int main() {
    return 0;
}
