// The refused twin of fixtures/product_values.cpp: a write through `std::get`
// is claimed to leave the component as it was.
#include <utility>

verified int rewritten(int a, int b)
    expects (0 <= b && b < 100)
    ensures (result == a)
{
    std::pair<int, int> held(a, b);
    std::get<0>(held) = b;
    return held.first;
}

int main() {
    return rewritten(0, 0);
}
