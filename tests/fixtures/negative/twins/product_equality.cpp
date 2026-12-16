// The refused twin of fixtures/product_equality.cpp: two pairs whose first
// components are equal are claimed to be equal.
#include <utility>

verified bool same_start(std::pair<int, int> a, std::pair<int, int> b)
    ensures (!result || a == b)
{
    return a.first == b.first;
}

int main() {
    return same_start({1, 2}, {1, 3}) ? 1 : 0;
}
