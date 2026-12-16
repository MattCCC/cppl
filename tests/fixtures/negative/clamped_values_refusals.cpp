// Forms of `std::clamp` still refused; driven by negative/clamped_values.sh.
#include <algorithm>
#include <functional>

// With a comparison, which the model does not state.
verified int compared(int value)
    ensures (result >= 0 && result <= 9)
{
    return std::clamp(value, 0, 9, std::less<int>{});
}

// Over `bool`, which is not modeled as an integer to clamp.
verified bool flag(bool value)
    ensures (true)
{
    return std::clamp(value, false, true);
}

// In a contract clause, where its precondition could not be owed.
verified int in_clause(int value)
    expects (value >= 0 && value <= 9)
    ensures (result == std::clamp(value, 0, 9))
{
    return value;
}

// Over a character type of a stated encoding, which is not modeled as an
// integer to clamp.
verified char32_t letter(char32_t value)
    ensures (true)
{
    return std::clamp(value, U'a', U'z');
}

// A reference bound to the result, which may designate a temporary bound
// that has ended: reference bindings are modeled only to tracked locals.
verified int kept(int value)
    ensures (result >= 0 && result <= 9)
{
    const int& within = std::clamp(value, 0, 9);
    return within;
}

// An argument that calls an algorithm with a comparison, which no model
// states: a modeled clamp is searched in its arguments.
verified int raised(int value)
    ensures (result >= 0 && result <= 9)
{
    return std::clamp(std::max(value, 1, std::less<int>{}), 0, 9);
}

int main() {
    return compared(1) + (flag(true) ? 1 : 0) + in_clause(2) + static_cast<int>(letter(U'b')) + kept(3) + raised(4);
}
