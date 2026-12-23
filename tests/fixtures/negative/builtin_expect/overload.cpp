// A function of the program that overloads the builtin's name returns what its
// own body says, which is not its first argument.
long __builtin_expect(long, int c) {
    return c;
}

verified long f(long x)
    ensures (result == x)
{
    return __builtin_expect(x, 9);
}

int main() {
    return f(0) == 9 ? 0 : 1;
}
