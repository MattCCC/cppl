// RFC 0032: CLI-006
// The twin of objective_cpp/domain.cpp: `successor` claims a successor two
// above its argument, read in `@Z` as in any C++ unit, and returns the one
// above it.

#include <cstdio>

law sum_commutes(@Z a, @Z b)
    proves (a + b == b + a);

verified int successor(int x)
    expects (x >= 0 && x < 1000)
    ensures (@Z(result) == @Z(x) + 2)
{
    return x + 1;
}

law exact_sum(int x, int y)
    proves (@Z(x) + @Z(y) - @Z(y) == @Z(x));

int main() {
    std::printf("%d\n", successor(41));
    return 0;
}
