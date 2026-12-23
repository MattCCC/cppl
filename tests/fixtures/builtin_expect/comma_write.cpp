// The expectations of negative/builtin_expect/comma_write.cpp with a left
// operand that names its variable and neither writes it nor reads what others
// may write.
constexpr int port = 0;

verified long written(int x)
    expects (x < 1000)
    ensures (result == x)
{
    int changed = 0;
    const long value = __builtin_expect(x, (changed, 1));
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
