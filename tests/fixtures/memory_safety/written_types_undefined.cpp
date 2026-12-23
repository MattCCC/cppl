// SPEC: MEM-047, MEM-048, MEM-049, EXPR-031
// The refused twin of written_types.cpp. Each function has undefined behavior
// that a reader hides which takes an expression standing in a type for an
// operand or an initializer: it divides by the zero `decltype(x)()` is, by
// the value of a type trait or by the operand of a cast, or it reads a local
// that has no initializer. None is covered, and no object is written.
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

template <int N, class T> using Pick = T;

int by_zero(int x) {
    if (x == 0) {
        return 0;
    }
    return 10 / decltype(x)();
}

unsigned remainder_by_zero(unsigned x) {
    if (x == 0u) {
        return 0u;
    }
    return 10u % (unsigned)decltype(x)();
}

int by_a_local(int x) {
    if (x == 0) {
        return 0;
    }
    int y = decltype(x)();
    return 10 / y;
}

int by_a_trait(int x) {
    if (x == 0) {
        return 0;
    }
    return 10 / __is_floating_point(decltype(x));
}

int by_an_operand(int x, int y) {
    if (x == 0) {
        return 0;
    }
    return 10 / static_cast<decltype(x)>(y);
}

int unwritten(int y) {
    decltype(y) x;
    return x;
}

int unwritten_alias() {
    Pick<7, int> x;
    return x;
}

int wild(int& y) {
    int* p = &y;
    decltype(p) q;
    return *q;
}
