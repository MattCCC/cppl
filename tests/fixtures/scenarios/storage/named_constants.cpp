// A named constant read in a body or a contract has the value C++ gives it:
// one declared `constexpr`, whose initializer the language checks, may call a
// function there; a plain `const` one is read as what initializes it.

constexpr unsigned twice(unsigned x) {
    return x + x;
}

constexpr unsigned ten = twice(5u);
constexpr unsigned sum = 2u + 3u;
constexpr unsigned shifted = 1u << 4;
const unsigned plain = 2u + 3u;

enum Color : unsigned { Red, Green, Blue };
const unsigned blue = Blue;

verified unsigned true_constexpr_initialized_by_a_call()
    ensures (result == 10u)
{
    return ten;
}

verified unsigned false_constexpr_initialized_by_a_call()
    ensures (result == 5u)
{
    return ten;
}

verified unsigned true_constexpr_sum()
    ensures (result == 5u)
{
    return sum;
}

verified unsigned true_plain_sum()
    ensures (result == 5u)
{
    return plain;
}

verified unsigned false_plain_sum()
    ensures (result == 6u)
{
    return plain;
}

verified unsigned true_named_by_an_enumerator()
    ensures (result == 2u)
{
    return blue;
}

verified unsigned false_named_by_an_enumerator()
    ensures (result == 1u)
{
    return blue;
}

verified unsigned true_constants_in_a_contract(unsigned x)
    expects (x < ten)
    ensures (result < ten + shifted)
{
    return x + shifted;
}

verified unsigned false_constants_in_a_contract(unsigned x)
    expects (x < ten)
    ensures (result < shifted)
{
    return x + shifted;
}

verified unsigned true_enumerator_in_a_contract(unsigned x)
    expects (x <= blue)
    ensures (result <= 2u)
{
    return x;
}
