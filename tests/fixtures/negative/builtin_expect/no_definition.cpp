// What a function does that another translation unit defines, or Clang itself,
// is not shown. A call of the builtin is a constant whatever its own second
// argument is, and evaluates that one too.
int declared(int x);

verified long unshown(int x)
    ensures (result == x)
{
    return __builtin_expect(x, true || declared(1) > 0);
}

verified long nested(int x)
    ensures (result == x)
{
    return __builtin_expect(x, __builtin_expect(1, 2147483647 + 1));
}

int main() {
    return static_cast<int>(unshown(0) + nested(0));
}
