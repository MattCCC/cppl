// DECLCOVER-031. The allocation is implicit in a modeled library call.
#include <vector>

unsigned changes = 0u;

verified unsigned observed(const unsigned& value)
    ensures (result == 0u)
{
    const unsigned before = value;
    std::vector<unsigned> storage;
    storage.push_back(1u);
    return value - before;
}

int main() {
    return observed(changes) == 0u ? 0 : 1;
}
