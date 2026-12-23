// SPEC: SPECEXPR-009
// Refused: each predicate would be the right operand alone, so a value of
// `Digit` could be negative. Nothing uses the last one.

type Digit = int where (self >= 0, self < 10);
type Enclosed = int where ((self >= 0, self < 10));
type Below(unsigned n) = unsigned where (n > 0u, self < n);

verified int negative()
    ensures (result == -3)
{
    Digit digit = -3;
    Enclosed enclosed = digit;
    return enclosed;
}

int main() {
    return negative() == -3 ? 0 : 1;
}
