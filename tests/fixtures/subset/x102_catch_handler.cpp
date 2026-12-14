// SPEC: CONSTRUCT-102, COVERAGE-041
// RFC 0022, the V1 verified subset: a verified body may use this construct, catch handler,
// and it is modeled. Its refused twin is negative/subset/x102_catch_handler.cpp.

verified unsigned probe(unsigned x)
    ensures (result == x)
{
    try {
        if (x > 1000u) {
            throw x;
        }
    } catch (int) {
        return 0u;
    } catch (unsigned thrown) {
        return thrown;
    }
    return x;
}

int main() {
    return probe(2u) == 2u && probe(2000u) == 2000u ? 0 : 1;
}
