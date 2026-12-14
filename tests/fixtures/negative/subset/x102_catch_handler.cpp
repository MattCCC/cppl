// SPEC: CONSTRUCT-102, COVERAGE-041
// RFC 0022: the refused twin of subset/x102_catch_handler.cpp (catch handler), the same
// program with one thing changed, so the construct is shown modeled rather than passed over.

verified unsigned probe(unsigned x)
    ensures (result == x)
{
    try {
        if (x > 1000u) {
            throw x;
        }
    } catch (unsigned) {
        return 0u;
    } catch (int thrown) {
        return static_cast<unsigned>(thrown);
    }
    return x;
}

int main() {
    return probe(2u) == 2u && probe(2000u) == 0u ? 0 : 1;
}
