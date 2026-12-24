// SPEC: CORRECT-007, TEMPLATE-001
// Another unit instantiates the template, and Clang may still compile a copy of
// it here to inline. A unit that declares the instantiation and does not make
// it states no contract of it, so nothing would tell that the loop may not end;
// it is refused for the contract it leaves unchecked.

template <typename T>
verified unsigned stepped(T n)
    ensures (result == 1u && n % 2u == 0u)
{
    T i = 0u;
    while (i != n)
        invariant (i % 2u == 0u)
    {
        i = i + 2u;
    }
    return 1u;
}

extern template unsigned stepped<unsigned>(unsigned);

int main() {
    return stepped<unsigned>(4u) == 1u ? 0 : 1;
}
