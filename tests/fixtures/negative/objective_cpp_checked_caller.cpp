// objective_cpp/unchecked_caller.mm's call made from checked code: a verified
// caller owes the callee's precondition, so the call that rules it out is
// refused here, where the Objective-C method making it is not checked (RFC
// 0032 CLI-013).

verified int clamp(int value, int maximum)
    expects (maximum >= 0)
    ensures (result >= 0 && result <= maximum)
{
    if (value < 0)
        return 0;
    if (value > maximum)
        return maximum;
    return value;
}

verified int checked_caller()
    ensures (result >= 0)
{
    return clamp(5, -1);
}
