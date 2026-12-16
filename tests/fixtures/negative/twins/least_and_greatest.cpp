// The refused twin of fixtures/least_and_greatest.cpp: the greatest of two
// values is claimed to be the second.
#include <algorithm>

verified int larger(int a, int b)
    ensures (result >= a && result == b)
{
    return std::max(a, b);
}

int main() {
    return larger(1, 2) == 2 ? 0 : 1;
}
