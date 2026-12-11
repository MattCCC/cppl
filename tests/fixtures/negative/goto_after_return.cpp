// SPEC: EDGECASE-089
// A label after a return is reached by the jump to it, so what follows it is a
// path of its own: a claim that the function always returns 1 is false. The
// accepted counterpart is `after_return` in fixtures/goto.cpp.

verified unsigned always_one(unsigned x)
    expects (x < 100u)
    ensures (result == 1u)
{
    if (x > 5u) {
        goto big;
    }
    return 1u;
big:
    return 2u;
}

int main() {
    return 0;
}
