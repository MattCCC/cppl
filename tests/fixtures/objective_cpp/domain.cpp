// domain.mm's C++L in a C++ unit: `@Z` means here exactly what it meant
// before Objective-C++ units were supported (SPEC.md 19.1, RFC 0032 CLI-006).

#include <cstdio>

law sum_commutes(@Z a, @Z b)
    proves (a + b == b + a);

verified int successor(int x)
    expects (x >= 0 && x < 1000)
    ensures (@Z(result) == @Z(x) + 1)
{
    return x + 1;
}

law exact_sum(int x, int y)
    proves (@Z(x) + @Z(y) - @Z(y) == @Z(x));

int main() {
    std::printf("%d\n", successor(41));
    return 0;
}
