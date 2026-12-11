// A refined local declared without an initializer would hold a value its
// predicate was never proven of.
#include <cstdint>

type Small = unsigned where (self < 10u);

verified unsigned refined(unsigned y)
    expects (y < 10u)
    ensures (result == y)
{
    Small s;
    s = y;
    return s;
}

int main() {
    return static_cast<int>(refined(0u));
}
