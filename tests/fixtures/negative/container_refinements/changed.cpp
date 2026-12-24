// SPEC: REFINE-010, REFINE-042, REFINE-061, STDMODEL-013, STDMODEL-021
// A local whose type refines a whole vector owes the predicate wherever it is
// changed: by an operation of its own, where it is moved from and by a call it is
// handed to. What an unsafe block changes owes nothing and states nothing.
#include <utility>
#include <vector>

type NonEmpty = std::vector<unsigned> where (self.size() > 0u);

verified void cleared()
    ensures (true)
{
    NonEmpty values(1u);
    values.clear();
}

verified void popped()
    ensures (true)
{
    NonEmpty values(2u);
    values.pop_back();
    values.pop_back();
}

verified void assigned(const std::vector<unsigned>& given)
    ensures (true)
{
    NonEmpty values(1u);
    values = given;
}

verified void assigned_by_move()
    ensures (true)
{
    NonEmpty values(1u);
    std::vector<unsigned> empty;
    values = std::move(empty);
}

// A container that is moved from has no known length.
verified void moved_from()
    ensures (true)
{
    NonEmpty values(1u);
    std::vector<unsigned> taken = std::move(values);
}

verified void moved_from_by_assignment()
    ensures (true)
{
    NonEmpty values(1u);
    std::vector<unsigned> taken;
    taken = std::move(values);
}

verified void change(std::vector<unsigned>& values)
    ensures (true)
{
    values.clear();
}

verified void handed()
    ensures (true)
{
    NonEmpty values(1u);
    change(values);
}

verified void captured()
    ensures (true)
{
    NonEmpty values(1u);
    auto clear = [&values]() { values.clear(); };
    clear();
}

verified void deduced(const NonEmpty& given)
    ensures (true)
{
    auto values = given;
    values.clear();
}

verified unsigned long long after_an_unsafe_block()
    ensures (result > 0u)
{
    NonEmpty values(1u);
    unsafe {
        values.clear();
    }
    return values.size();
}

// The head of the loop relies on the predicate, so each iteration owes it.
verified void unsafe_in_a_loop(unsigned count)
    ensures (true)
{
    NonEmpty values(1u);
    unsigned i = 0u;
    while (i < count)
        decreases (count - i)
    {
        unsafe {
            values.clear();
        }
        ++i;
    }
}

int main() {
    return 0;
}
