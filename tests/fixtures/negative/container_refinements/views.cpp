// SPEC: REFINE-042, STDMODEL-013, STDMODEL-014
// A local whose type refines a whole span owes the predicate where it is made.
#include <span>
#include <vector>

type Window = std::span<unsigned> where (self.size() > 0u);

verified void viewed()
    ensures (true)
{
    std::vector<unsigned> values;
    Window window(values);
}

int main() {
    return 0;
}
