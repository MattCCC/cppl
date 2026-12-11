// SPEC: CEX-002
// True of every value - x * x + x = x * (x + 1) is even, and wrapping modulo
// 2^32 keeps its parity - but beyond what this implementation's automation
// proves, so it is refused. No value makes it false, so no counterexample is
// reported, and the refusal stands all the same: finding none proves nothing.

law square_plus_value_is_even(unsigned int x)
    proves ((x * x + x) % 2u == 0u);

int main() {
    return 0;
}
