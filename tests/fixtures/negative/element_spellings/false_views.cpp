// As false_contracts.cpp, of a view, whose class C++17 does not have.
#include <span>

template <class> using View = std::span<const unsigned>;
template <class T> using Constant = std::span<const T>;

verified long long viewed(View<int> values)
    expects (readable(values) && values.size() == 1u)
    ensures (result <= 2147483647LL)
{
    return values[0];
}

// The pattern adds `const` to the argument, so nothing grants a write.
verified long long writable_constant(Constant<unsigned> values)
    expects (writable(values) && values.size() == 1u)
    ensures (result == 0)
{
    return 0;
}

int main() {
    const unsigned large[1]{4000000000u};
    return viewed(large) <= 2147483647LL ? 0 : 1;
}
