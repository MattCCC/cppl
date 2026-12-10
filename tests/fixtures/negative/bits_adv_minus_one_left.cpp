// SPEC: DEFINEDBEHAVIOR-005
// -1 is one below the operands a signed left shift may take: undefined before
// C++20, however small the result.
verified int doubled(int x)
    expects (x >= -1 && x <= 100)
    ensures (result == x * 2)
{
    return x << 1;
}
