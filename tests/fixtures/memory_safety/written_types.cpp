// SPEC: MEM-047, MEM-048, MEM-049, EXPR-031
// Expressions that stand in a type are no operands and no initializers of the
// bodies the profile lowers: a cast converts its operand, a local whose type
// is written with `decltype` or with a template argument holds what its
// initializer gives it, and `decltype(x)()` is zero. Every function is
// covered. The refused twin is written_types_undefined.cpp.
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

template <int N, class T> using Pick = T;

struct Plain {
    int a;
    int b;
};

unsigned quotient(int x, unsigned y) {
    if (y == 0u) {
        return 3u;
    }
    return 10u / static_cast<decltype(y)>(y);
}

int declared(int y) {
    decltype(y) x = 3;
    Pick<7, int> z = x;
    return 6 / z;
}

int copied(int y) {
    Plain s{y, 2};
    decltype(s) t = s;
    return t.b;
}

int listed(int y) {
    decltype(y) a[2] = {y, 1};
    return a[1];
}

int zeroed(int x) {
    int y = decltype(x)();
    return y + 1;
}
