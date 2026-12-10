// SPEC: DEFINEDBEHAVIOR-005, ARITH-008
// A negative value shifted right is implementation-defined before C++20 and
// defined since; the verifier owes a nonnegative operand in every mode today.
verified int short_halved(short s)
    ensures (result <= 16383)
{
    return s >> 1;
}
