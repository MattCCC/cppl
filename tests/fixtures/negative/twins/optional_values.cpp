// The refused twin of fixtures/optional_values.cpp: the value given in a
// payload's place is claimed to be returned also where a payload is held.
#include <optional>

verified int or_given(std::optional<int> count, int otherwise)
    ensures (result == otherwise)
{
    return count.value_or(otherwise);
}

int main() {
    return or_given(std::nullopt, 4) == 4 ? 0 : 1;
}
