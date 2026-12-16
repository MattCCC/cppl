// SPEC: TEMPLATE-001, TEMPLATE-003, CONTRACT-005
// The twin of `abbreviated_definitions.cpp`: the definition written apart does
// not do what the declaration claims at one of the types the unit calls it
// with, so the unit is refused.

template <typename T, typename U>
concept Fits = sizeof(T) == sizeof(U);

verified bool reaches(auto x, Fits<decltype(x)> auto y)
    ensures (result == (x <= y));

bool reaches(auto from, Fits<decltype(from)> auto to) {
    return from < to;
}

int main() {
    return reaches(3u, 4u) ? 0 : 1;
}
