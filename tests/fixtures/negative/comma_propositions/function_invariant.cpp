// SPEC: SPECEXPR-009
// Refused: an invariant is owed before the body and after it, and each of these
// would be the right operand alone in both. The refusal is reported once.

verified int plain(int x)
    invariant (x > 0, x < 9)
    ensures (result == x)
{
    return x;
}

verified int enclosed(int x)
    invariant ((x > 0, x < 9))
    ensures (result == x)
{
    return x;
}

int main() {
    return plain(-3) + enclosed(-4) == -7 ? 0 : 1;
}
