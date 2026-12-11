// Side effects inside an expression (SPEC.md EXPR-002, EXPR-020,
// COVERAGE-019): an assignment, a compound assignment, `++` and `--` whose
// value is read, and the comma operator. Each is lowered as a write of its own
// before the statement that holds it, in the order C++ sequences, and the
// statement reads the value it yields: the object it wrote, or for `x++` the
// value before. The refused counterparts, effects C++ does not sequence with
// another access to the same storage or evaluates only on some paths, are
// `negative/nested_*.cpp`, driven by `negative/nested_effects.sh`.
#include <cstdio>
#include <vector>

verified unsigned postfix(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    unsigned y = x++;
    return y;
}

verified unsigned prefix(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    unsigned y = ++x;
    return y;
}

verified unsigned decremented(unsigned x)
    expects (x > 0u && x < 100u)
    ensures (result == x - 1u)
{
    unsigned y = --x;
    return y;
}

// An assignment yields the object it assigned, and `a = b = 5u` assigns both.
verified unsigned assigned(unsigned x)
    ensures (result == 7u)
{
    unsigned y = 0u;
    y = (x = 7u);
    return y + 0u * x;
}

verified unsigned chained(unsigned x)
    ensures (result == 10u)
{
    unsigned a = 0u;
    unsigned b = 0u;
    a = b = 5u;
    return a + b + 0u * x;
}

verified unsigned compound(unsigned x)
    expects (x < 100u)
    ensures (result == x + 3u)
{
    unsigned y = (x += 3u);
    return y;
}

// The value an assignment yields is the one the object holds: 300 converted
// to `unsigned char` is 44.
verified unsigned narrowed(unsigned x)
    ensures (result == 44u)
{
    unsigned char c = 0u;
    unsigned wide = 300u;
    unsigned y = (c = wide);
    return y + 0u * x;
}

verified unsigned returned(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    return x++;
}

// The left operand of a comma is evaluated, with its effects, before the
// right.
verified unsigned comma(unsigned x)
    expects (x < 100u)
    ensures (result == x + 2u)
{
    unsigned y = (x++, x + 1u);
    return y;
}

verified unsigned index_postfix(unsigned i)
    expects (i < 3u)
    ensures (result == i + 1u)
{
    unsigned a[4] = {0u, 0u, 0u, 0u};
    a[i++] = 9u;
    return i;
}

verified unsigned element_value(unsigned i)
    expects (i < 4u)
    ensures (result == 3u)
{
    unsigned a[4] = {0u, 0u, 0u, 0u};
    unsigned y = (a[i] = 3u);
    return y;
}

verified bool condition(unsigned x)
    expects (x < 100u)
    ensures (result)
{
    if ((x = x + 1u) != 0u) {
        return true;
    }
    return false;
}

verified unsigned plus_one(unsigned v)
    expects (v < 200u)
    ensures (result == v + 1u)
{
    return v + 1u;
}

// An argument's effects are sequenced before the call.
verified unsigned argument(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    return plus_one(x++);
}

verified unsigned pushed(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    std::vector<unsigned> v;
    v.push_back(x++);
    return x;
}

verified unsigned two_effects(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == x + y + 1u)
{
    unsigned z = x++ + y;
    return z + 0u * x + 1u;
}

// A `while` condition may write what it tests: `k--` runs once per test, the
// last one included, so the loop leaves `k` wrapped past zero.
verified unsigned countdown(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned steps = 0u;
    unsigned k = n;
    while (k-- > 0u)
        invariant (steps + k == n && k <= n)
        decreases (k)
    {
        ++steps;
    }
    return steps;
}

verified unsigned counted(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned i = 0u;
    for (unsigned seen = 0u; (seen = i) < n; ++i)
        invariant (i <= n)
        decreases (n - i)
    {
    }
    return i;
}

// A `do` loop's condition runs where each iteration ends, its effects
// included: `--k` brings `k` to zero on the test that leaves the loop.
verified unsigned do_countdown(unsigned n)
    expects (n > 0u && n < 100u)
    ensures (result == n)
{
    unsigned steps = 0u;
    unsigned k = n;
    do
        invariant (steps + k == n && k <= n && k > 0u)
        decreases (k)
    {
        ++steps;
    } while (--k > 0u);
    return steps;
}

// A `switch` evaluates its condition once, with its effects, before any
// comparison: `x++` compares the value `x` held and leaves it one past.
verified unsigned switched(unsigned x)
    expects (x == 3u)
    ensures (result == 14u)
{
    unsigned seen = 0u;
    switch (x++) {
        case 3u:
            seen = 10u;
            break;
        default:
            break;
    }
    return seen + x;
}

// A braced list evaluates each element, with its effects, before the next:
// the second element reads `x` after the first's increment, and the first
// element of `{x, x++}` is read before the second's.
struct Pair {
    unsigned a;
    unsigned b;
};

verified unsigned listed(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 1u)
{
    Pair p{x++, x};
    return p.a + p.b;
}

verified unsigned listed_before(unsigned x)
    expects (x < 100u)
    ensures (result == 3u * x + 1u)
{
    unsigned a[2] = {x, x++};
    return a[0] + a[1] + x;
}

// A container's initializer list is a braced list too.
verified unsigned listed_vector(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 1u)
{
    std::vector<unsigned> v{x, x++};
    return v[0] + x;
}

// From C++17 an assignment's right operand, with its effects, is evaluated
// before its left (C++17 [expr.ass]): `a[i] = i++` assigns the element after
// the one `i` designated, `a[i++] = i` assigns the value `i` held first, and
// `x = x++` leaves `x` as it was.
verified unsigned assigned_after(unsigned i)
    expects (i < 3u)
    ensures (result == i)
{
    unsigned a[4] = {0u, 0u, 0u, 0u};
    a[i] = i++;
    return a[i];
}

verified unsigned index_after(unsigned i)
    expects (i < 3u)
    ensures (result == i + 1u)
{
    unsigned a[4] = {9u, 9u, 9u, 9u};
    a[i++] = i;
    return i;
}

verified unsigned self_postfix(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    x = x++;
    return x;
}

verified unsigned add_postfix(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 1u)
{
    x += x++;
    return x;
}

struct Counter {
    unsigned count;

    verified unsigned reset(unsigned to)
        expects (count < 100u && to < 100u)
        ensures (result == to)
    {
        unsigned y = (count = to);
        return y;
    }
};

// A condition variable's initializer is a declaration's: its effect is a step
// of its own before the dispatch, or the test, reads the variable.
verified unsigned switch_variable(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    switch (unsigned v = x++) {
        case 0u:
            return 1u;
        default:
            return v + 1u;
    }
}

verified unsigned if_variable(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    if (unsigned v = x++) {
        return v + 1u;
    }
    return x;
}

int main() {
    Counter counter{1u};
    std::printf("%u %u %u %u %u %u %u %u %u %u %u %d %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u\n",
                postfix(1u), prefix(1u), decremented(4u), assigned(2u), chained(3u), compound(6u), narrowed(0u),
                returned(4u), comma(5u), index_postfix(1u), element_value(2u), condition(7u) ? 1 : 0, argument(8u),
                pushed(3u), two_effects(1u, 2u), counter.reset(5u), countdown(6u), counted(7u), do_countdown(5u),
                switched(3u), listed(4u), listed_before(4u), listed_vector(4u), assigned_after(1u), index_after(1u),
                self_postfix(5u), add_postfix(5u), switch_variable(0u), switch_variable(4u), if_variable(0u),
                if_variable(7u));
    return 0;
}
