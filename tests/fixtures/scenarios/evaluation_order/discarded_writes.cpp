// SPEC: EXPR-002, EXPR-015, EXPR-017, DEFINEDBEHAVIOR-010
// STANDARDS: c++17 c++20 c++23 c++26

struct Samples {
    unsigned first;
    unsigned second;
    unsigned third;
};

verified unsigned true_ordered_writes(bool pick)
    ensures (result == (pick ? 123u : 456u))
{
    unsigned x = 0u;
    pick ? ++x : x += 4u;
    const Samples observed{x, ++x, ++x};
    return observed.first * 100u + observed.second * 10u + observed.third;
}

verified unsigned true_evaluated_operands()
    ensures (result == 2u)
{
    unsigned x = 0u;
    const bool a = true && ++x != 0u;
    const bool b = false || ++x == 2u;
    return a && b ? x : 0u;
}

verified unsigned true_initialized_after_address(unsigned y)
    ensures (result == y)
{
    unsigned x;
    static_cast<void>(&x);
    x = y;
    return x;
}

int main() {
    return true_ordered_writes(true) == 123u && true_ordered_writes(false) == 456u &&
                   true_evaluated_operands() == 2u && true_initialized_after_address(8u) == 8u
               ? 0
               : 1;
}
