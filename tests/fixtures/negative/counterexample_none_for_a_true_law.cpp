// SPEC: CEX-002
// True of every value - a square leaves 0 or 1 modulo 4, and wrapping modulo
// 2^32 keeps that remainder - but beyond what this implementation's automation
// proves, so it is refused. No value makes it false, so no counterexample is
// reported, and the refusal stands all the same: finding none proves nothing.

law square_modulo_four(unsigned int x)
    proves ((x * x) % 4u < 2u);

int main() {
    return 0;
}
