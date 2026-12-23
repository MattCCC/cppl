// The right operand of a comma may be a constant while the left one writes, or
// reads volatile storage. The call does both: `written(0)` is 1.
volatile int port = 0;

verified long written(int x)
    expects (x < 1000)
    ensures (result == x)
{
    int changed = 0;
    const long value = __builtin_expect(x, (changed = 1, 1));
    return value + changed;
}

verified long observed(int x)
    ensures (result == x)
{
    return __builtin_expect(x, (port, 1));
}

int main() {
    return static_cast<int>(written(0) + observed(0));
}
