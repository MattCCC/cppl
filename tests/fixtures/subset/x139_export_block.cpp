// SPEC: CONSTRUCT-139, MODULE-002, COVERAGE-074
export module exported;
export {
    extern "C++" unsigned step(unsigned);
}

extern "C++" {
verified unsigned step(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    return x + 1u;
}
}
