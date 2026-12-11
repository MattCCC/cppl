// The refused twins of tests/fixtures/lambdas.cpp: each function claims one
// thing past what C++ computes where its lambda is called, and is refused for
// it by tests/negative/lambdas.sh (SPEC.md EXPR-029, CONSTRUCT-078).

#include <array>
#include <cstddef>
#include <vector>

// A copy claimed to see a later write.
verified int copied_before_write(int x)
    expects (x >= 0 && x < 100)
    ensures (result == 51)
{
    int base = x;
    auto add = [base](int y) {
        return base + y;
    };
    base = 50;
    return add(1);
}

// A reference capture claimed to see the value where it was made.
verified int referenced_after_write(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 1)
{
    int base = x;
    auto add = [&base](int y) {
        return base + y;
    };
    base = 50;
    return add(1);
}

// Two calls claimed to write once.
verified int written_twice(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 1)
{
    int total = x;
    auto bump = [&total]() {
        total = total + 1;
    };
    bump();
    bump();
    return total;
}

// `[=]` claimed to see what `[&]` wrote later.
verified int capture_defaults(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + x + 2)
{
    int a = x;
    int b = x;
    auto copy_all = [=]() {
        return a + b;
    };
    auto refer_all = [&]() {
        b = b + 1;
    };
    refer_all();
    return copy_all() + 1;
}

// The copy `[&, a]` makes claimed to be the variable.
verified int mixed_defaults(int x)
    expects (x >= 0 && x < 100)
    ensures (result == 52)
{
    int a = x;
    int b = 0;
    auto mix = [&, a]() {
        b = a + 1;
    };
    a = 50;
    mix();
    auto other = [=, &b]() {
        b = b + 1;
        return a;
    };
    const int fifty = other();
    return fifty == 50 ? b : 0;
}

// An init-capture claimed to see a later write.
verified int init_captured(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 11)
{
    int y = x;
    auto plus = [n = y + 5](int z) {
        return n + z;
    };
    y = y + 1;
    return plus(5);
}

// An init-capture claimed to be what it shadows.
verified int shadowing_init(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto next = [x = x + 1]() {
        return x;
    };
    return next();
}

// A reference to a copy claimed to see the variable.
verified int reference_to_copy(int x)
    expects (x >= 0 && x < 100)
    ensures (result == 9)
{
    int base = x;
    auto read = [base]() {
        const int& r = base;
        return r;
    };
    base = 9;
    return read();
}

// A copy claimed to be reached by a write through a reference parameter.
verified int copy_beside_reference(int x)
    expects (x >= 0 && x < 100)
    ensures (result == 7)
{
    int base = x;
    auto swap_in = [base](int& r) {
        r = 7;
        return base;
    };
    return swap_in(base);
}

// A reference capture claimed apart from the parameter designating it.
verified int aliased_capture(int x)
    expects (x >= 0 && x < 100)
    ensures (result == 1)
{
    int a = x;
    auto both = [&a](int& b) {
        a = 1;
        b = 2;
        return a;
    };
    return both(a);
}

struct Account {
    int balance;

    // A member read through `this` claimed unchanged by the addition.
    verified int peek() const
        expects (balance >= 0 && balance < 100)
        ensures (result == balance)
    {
        auto next = [this]() {
            return balance + 1;
        };
        return next();
    }

    // A member written through `this` claimed unwritten.
    verified void deposit(int amount)
        expects (amount >= 0 && amount <= 1000 && balance >= 0 && balance <= 1000000)
        ensures (balance == old(balance))
    {
        auto add = [this](int v) {
            balance = balance + v;
        };
        add(amount);
    }
};

// A generic lambda's addition claimed for every `int`.
verified int generic(int x)
    ensures (result == 2 * x)
{
    auto twice = [](auto v) {
        return v + v;
    };
    return twice(x);
}

// A variadic generic lambda's fold claimed to drop an element.
verified int variadic(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + x)
{
    auto sum = [](auto... values) {
        return (values + ...);
    };
    return sum(x, x, 1);
}

// A lambda called where it is written, claimed to compute another product.
verified int immediately_invoked(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x * 2)
{
    return [x]() {
        return x * 3;
    }();
}

// A default argument claimed to be another.
verified int defaulted(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 4)
{
    auto plus = [](int v, int w = 3) {
        return v + w;
    };
    return plus(x);
}

// A widened value claimed to change.
verified long widened(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 1)
{
    auto widen = [](int v) -> long {
        return v;
    };
    return widen(x);
}

type Positive = int where (self > 0);

// A refined parameter claimed to admit 0.
verified int refined(int x)
    expects (x >= 0 && x < 100)
    ensures (result > 0)
{
    auto keep = [](Positive v) -> Positive {
        return v;
    };
    return keep(x);
}

// A negation claimed defined for every `int`.
verified int magnitude(int x)
    ensures (result >= 0)
{
    auto absolute = [](int v) {
        if (v < 0) {
            return -v;
        }
        return v;
    };
    return absolute(x);
}

// An early return claimed to write.
verified int early_void(int x)
    expects (x >= -5 && x < 100)
    ensures (result == x)
{
    int kept = 0;
    auto keep = [&kept](int v) {
        if (v < 0) {
            return;
        }
        kept = v;
    };
    keep(x);
    return kept;
}

// A write through a reference parameter claimed not to reach the argument.
verified void bumped(int& out)
    expects (out >= 0 && out < 100)
    ensures (out == old(out))
{
    auto bump = [](int& v) {
        v = v + 1;
    };
    bump(out);
}

// The assignment claimed to come before the call's write.
verified int assigned_over(int x)
    expects (x >= 0 && x < 100)
    ensures (result == 8)
{
    int total = x;
    auto bump = [&total]() {
        total = total + 1;
        return 7;
    };
    bump();
    total = bump();
    return total;
}

// A call in an argument claimed not to run.
verified int nested_calls(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 1)
{
    auto next = [](int v) {
        return v + 1;
    };
    return next(next(x));
}

verified int positive(int v)
    expects (v > 0)
    ensures (result == v)
{
    return v;
}

// A callee's precondition the lambda's argument does not meet.
verified int through_callee(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto call = [](int v) {
        return positive(v);
    };
    return call(x);
}

// The inner lambda's addition claimed twice.
verified int nested_lambdas(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 3)
{
    auto outer = [x]() {
        auto inner = [x]() {
            return x + 1;
        };
        return inner() + 1;
    };
    return outer();
}

// The inner lambda's copy claimed to be its parameter plus one.
verified int parameter_captured(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 3)
{
    auto outer = [](int a) {
        auto inner = [a]() {
            return a + 1;
        };
        return inner() + 1;
    };
    return outer(x);
}

// The first closure's copy claimed to be the second's.
verified int two_copies(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + x + 20)
{
    int value = x;
    auto first = [value]() {
        return value;
    };
    value = value + 10;
    auto second = [value, &first]() {
        return first() + value;
    };
    return second();
}

// The inner lambda claimed to read the outer one's copy.
verified int read_through_another(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + x)
{
    int value = x;
    auto first = [&value]() {
        return value;
    };
    auto second = [value, &first]() {
        const int seen = first();
        return seen + value;
    };
    value = value + 10;
    return second();
}

// A subtraction in a template's lambda, claimed an addition, and owed for
// `int` at its least value.
template <typename T>
verified T successor(T x)
    expects (x < 100)
    ensures (result == x + 1)
{
    auto next = [x]() {
        return x - 1;
    };
    return next();
}

// A condition claimed for a value it does not hold of.
verified int in_condition(int x)
    expects (x >= 0 && x < 101)
    ensures (result == 1)
{
    auto small = [](int v) {
        return v < 100;
    };
    if (small(x)) {
        return 1;
    }
    return 0;
}

// Each branch's closure claimed not to add.
verified int closure_in_branches(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    int total = x;
    if (x > 50) {
        auto bump = [&total]() {
            total = total + 1;
        };
        bump();
    } else {
        auto bump = [total]() {
            return total + 1;
        };
        total = bump();
    }
    return total;
}

// A call in a loop claimed to add one where it adds two.
verified unsigned counted(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned count = 0u;
    auto step = [&count]() {
        count = count + 2u;
    };
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && count == i)
        decreases (n - i)
    {
        step();
    }
    return count;
}

// A copy made before a loop claimed to follow the variable through it.
verified int copied_before_loop(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 3)
{
    int base = x;
    auto read = [base]() {
        return base;
    };
    int seen = 0;
    for (unsigned i = 0u; i < 3u; ++i)
        invariant (i <= 3u && base == x + static_cast<int>(i) && (i == 0u || seen == base))
        decreases (3u - i)
    {
        base = base + 1;
        seen = read();
    }
    return seen;
}

// A copy made in each iteration claimed to be the one made before the loop.
verified int created_in_loop(unsigned n)
    expects (n < 100u)
    ensures (result == 1)
{
    int total = 0;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && total == static_cast<int>(i))
        decreases (n - i)
    {
        auto step = [total]() {
            return total + 1;
        };
        total = step();
    }
    return total;
}

// An element written past the container's end.
verified unsigned marked_in_loop(unsigned n)
    expects (n < 5u)
    ensures (result == n)
{
    std::array<unsigned, 3> cells{0u, 0u, 0u};
    auto mark = [&cells](unsigned i) {
        cells[i] = 1u;
    };
    unsigned i = 0u;
    for (; i < n; ++i)
        invariant (i <= n)
        decreases (n - i)
    {
        mark(i);
    }
    return i;
}

// The condition's last write claimed not to happen.
verified unsigned stepped_condition(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned count = 0u;
    auto step = [&count, n]() {
        count = count + 1u;
        return count <= n;
    };
    while (step())
        invariant (count <= n)
        decreases (n + 1u - count)
    {
    }
    return count;
}

// The increment claimed to step by two.
verified unsigned stepped_increment(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    auto next = [](unsigned v) {
        return v + 2u;
    };
    unsigned i = 0u;
    for (; i < n; i = next(i))
        invariant (i <= n)
        decreases (n - i)
    {
    }
    return i;
}

// The vector the lambda grows claimed to be as empty as before the loop.
verified std::size_t pushed_in_loop(unsigned n)
    expects (n < 4u)
    ensures (result == 0ul)
{
    std::vector<unsigned> values;
    auto add = [&values]() {
        values.push_back(1u);
    };
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        add();
        ++i;
    }
    return values.size();
}

int main() {
    return successor(3) == 4 ? 0 : 1;
}
