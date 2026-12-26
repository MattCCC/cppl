#include <vector>

unsigned changes = 0u;

verified unsigned observed(const unsigned& value)
    ensures (result == 1u)
{
    const unsigned before = value;
    std::vector<unsigned> storage;
    storage.push_back(1u);
    return value - before;
}

int main() {
    return observed(changes) == 0u ? 0 : 1;
}
