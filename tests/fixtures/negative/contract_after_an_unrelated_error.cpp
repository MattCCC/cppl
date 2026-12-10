// A contract is read whatever was reported before it. The first function's
// postcondition is refused, and that refusal must not also swallow the second
// function's contract, which is false and must be reported as false rather than
// dropped without a word. Floating point is not modeled, so the comparison
// with `x / 2.0` cannot be stated.
verified unsigned halves(unsigned x)
    ensures (result == x / 2.0)
{
    return x;
}

verified unsigned claims_zero(unsigned x)
    expects (x > 0u)
    ensures (result == 0u)
{
    return x;
}

int main() {
    return 0;
}
