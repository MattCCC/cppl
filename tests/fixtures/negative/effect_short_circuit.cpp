// SPEC: EXPR-002, EXPR-020
// Refused: `c && x++ != 0u`: the increment is evaluated only when `c` holds.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned short_circuit(unsigned x, bool c)
    expects (x < 100u)
    ensures (result == x)
{
    bool d = c && (x++ != 0u);
    return d ? x : x;
}

int main() {
    return 0;
}
