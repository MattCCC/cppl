// SPEC: EXPR-025, EXPR-031, COVERAGE-030, CONSTRUCT-069
// Constructs that hold an expression and are not modeled. Each was read as the
// expression it holds, or could be, and is refused by name instead:
// `negative/written_types.sh`.

#include <typeinfo>

struct Row {
    int head;
    int cells[8];
};

// The value of a type trait is no value of what its operand names.
verified bool trait(int x)
    ensures (result == (x != 0))
{
    return __is_integral(decltype(x));
}

law trait_is_the_name(int x)
    expects (x != 0)
    proves (!__is_integral(decltype(x)) == (x == 0));

// An offset is no index.
verified unsigned long offset(unsigned long x)
    expects (x < 8)
    ensures (result == x)
{
    return __builtin_offsetof(Row, cells[x]);
}

verified int line()
    ensures (result == 0)
{
    return __builtin_LINE();
}

// The reference binds the temporary `decltype(x)()` makes, and not `x`.
verified int bound(int x)
    ensures (result == x)
{
    const int& r = decltype(x)();
    return r;
}

struct Shape {
    virtual ~Shape() = default;
};

struct Circle final : Shape {};

// The type named is `const Shape&`, whatever the class of the object within it.
verified bool observed(Circle c)
    ensures (result)
{
    return typeid(decltype(static_cast<const Shape&>(c))) == typeid(Circle);
}

int main() {
    return 0;
}
