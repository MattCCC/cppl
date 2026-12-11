// SPEC: COVERAGE-070
// C++26 pack indexing selects one element of a pack. It is not modeled, so it is
// refused by name rather than read as some element. Its twin, first_of in
// fixtures/fold_expressions.cpp, names the first element as a parameter of
// its own.
template <typename... Values>
verified unsigned first_of(Values... values)
    ensures (result == 1u)
{
    return values...[0];
}

int main() {
    return first_of(1u, 2u) == 1u ? 0 : 1;
}
