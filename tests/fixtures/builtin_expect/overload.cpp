// The call of negative/builtin_expect/overload.cpp with an argument of type
// `long`, for which overload resolution selects the builtin.
long __builtin_expect(long, int c) {
    return c;
}

verified long f(long x)
    ensures (result == x)
{
    return __builtin_expect(x, 9L);
}

int main() {
    return f(0) == 0 ? 0 : 1;
}
