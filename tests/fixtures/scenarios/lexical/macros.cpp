// SPEC: SRCCOMPAT-001, TU-001
// Code of verified bodies may come from macros, and is read as expanded.

#define SQUARE_WRONG(x) x* x
#define SQUARE(x) ((x) * (x))
#define LIMIT 10u
#define RETURN_LIMIT return LIMIT
#define TWICE(x) SQUARE_WRONG(2u) / 2u * x

verified unsigned true_macro_without_parentheses()
    ensures (result == 5u)
{
    const unsigned x = 2u;
    return SQUARE_WRONG(x + 1u);
}

verified unsigned false_macro_without_parentheses()
    ensures (result == 9u)
{
    const unsigned x = 2u;
    return SQUARE_WRONG(x + 1u);
}

verified unsigned true_macro_with_parentheses()
    ensures (result == 9u)
{
    const unsigned x = 2u;
    return SQUARE(x + 1u);
}

verified unsigned true_statement_from_a_macro()
    ensures (result == 10u)
{
    RETURN_LIMIT;
}

verified unsigned true_nested_macros(unsigned x)
    expects (x < 100u)
    ensures (result == 2u * x)
{
    return TWICE(x);
}

#undef LIMIT
#define LIMIT 20u

verified unsigned true_macro_as_defined_here()
    ensures (result == 20u)
{
    RETURN_LIMIT;
}

verified unsigned false_macro_as_defined_before()
    ensures (result == 10u)
{
    RETURN_LIMIT;
}
