// SPEC: TEMPLATE-001
// Which function a call means is Clang's answer: templates against ordinary
// functions, partial ordering, constraints, conversions.
#include <concepts>

template <typename T>
verified unsigned pick(T)
    ensures (result == 1u)
{
    return 1u;
}

verified unsigned pick(int)
    ensures (result == 2u)
{
    return 2u;
}

verified unsigned true_plain_function_wins()
    ensures (result == 2u)
{
    return pick(1);
}

verified unsigned true_template_is_the_better_match()
    ensures (result == 1u)
{
    return pick(1u);
}

verified unsigned true_explicit_template_arguments()
    ensures (result == 1u)
{
    return pick<int>(1);
}

verified unsigned false_plain_function_for_a_byte()
    ensures (result == 2u)
{
    const char c = 'a';
    return pick(c);
}

template <typename T>
    requires std::integral<T>
verified unsigned kind(T)
    ensures (result == 1u)
{
    return 1u;
}

template <typename T>
    requires std::integral<T> && std::unsigned_integral<T>
verified unsigned kind(T)
    ensures (result == 2u)
{
    return 2u;
}

verified unsigned true_more_constrained()
    ensures (result == 2u)
{
    return kind(1u);
}

verified unsigned true_less_constrained()
    ensures (result == 1u)
{
    return kind(1);
}

verified unsigned with_default(unsigned x, unsigned y = 5u)
    ensures (result == x + y)
{
    return x + y;
}

verified unsigned true_default_argument()
    ensures (result == 6u)
{
    return with_default(1u);
}

verified unsigned false_default_argument_is_zero()
    ensures (result == 1u)
{
    return with_default(1u);
}

namespace first {
struct Tag {
    unsigned value;
};
verified unsigned found(Tag)
    ensures (result == 1u)
{
    return 1u;
}
} // namespace first

verified unsigned true_found_by_the_argument()
    ensures (result == 1u)
{
    return found(first::Tag{4u});
}
