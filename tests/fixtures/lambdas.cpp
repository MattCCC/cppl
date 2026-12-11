// Lambdas in verified bodies (SPEC.md B.23 EXPR-029, F.13, N.71 COVERAGE-071,
// N.72 COVERAGE-072, X.78 CONSTRUCT-078).
//
// A lambda's call is an ordinary member call whose callee, the lambda's body,
// carries no contract of its own, so the body is verified where each call
// stands, as Clang resolved that call: for a generic lambda, the specialization
// the call runs. Each operation of the body owes there what it owes anywhere,
// and each verified function it calls owes its precondition. A copy a lambda
// captures holds the value its variable had where the closure was created, and
// no later write of the variable reaches it; a capture by reference names the
// caller's own storage, so the body's writes are the caller's, and what they
// reach through a reference parameter is followed as any write is; `this`,
// captured, is the caller's implicit object. Each function is the accepted twin
// of a false claim in tests/fixtures/negative/lambda_false_claims.cpp, refused
// by tests/negative/lambdas.sh, which also refuses by name every form this
// implementation does not model. `main` runs every function and checks what it
// computes.

#include <array>
#include <cstddef>
#include <vector>

// ---- captures ------------------------------------------------------------------

// A copy is the value where the closure is created.
// SPEC: CONSTRUCT-078, EXPR-029
verified int copied_before_write(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 1)
{
    int base = x;
    auto add = [base](int y) {
        return base + y;
    };
    base = 50;
    return add(1);
}

// A reference capture reads the variable where the call runs.
// SPEC: CONSTRUCT-078, EXPR-029
verified int referenced_after_write(int x)
    expects (x >= 0 && x < 100)
    ensures (result == 51)
{
    int base = x;
    auto add = [&base](int y) {
        return base + y;
    };
    base = 50;
    return add(1);
}

// Each call's writes through a reference capture are the caller's.
// SPEC: CONSTRUCT-078, COVERAGE-071
verified int written_twice(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 2)
{
    int total = x;
    auto bump = [&total]() {
        total = total + 1;
    };
    bump();
    bump();
    return total;
}

// `[=]` copies what the body names and `[&]` refers to it; each default can be
// overridden for a name.
// SPEC: CONSTRUCT-078
verified int capture_defaults(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + x + 1)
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

// SPEC: CONSTRUCT-078
verified int mixed_defaults(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 2)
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

// An init-capture is evaluated where the closure is created; a later write of
// what it read does not reach it. One may share the name of what it reads.
// SPEC: CONSTRUCT-078
verified int init_captured(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 10)
{
    int y = x;
    auto plus = [n = y + 5](int z) {
        return n + z;
    };
    y = y + 1;
    return plus(5);
}

// SPEC: CONSTRUCT-078
verified int shadowing_init(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 1)
{
    auto next = [x = x + 1]() {
        return x;
    };
    return next();
}

// A reference the body binds to a copy designates the copy.
// SPEC: CONSTRUCT-078
verified int reference_to_copy(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    int base = x;
    auto read = [base]() {
        const int& r = base;
        return r;
    };
    base = 9;
    return read();
}

// A write through a reference parameter does not reach a copy of what it
// designates, and a reference capture and a reference parameter designating
// the same local are one place.
// SPEC: CONSTRUCT-078, EXPR-029
verified int copy_beside_reference(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    int base = x;
    auto swap_in = [base](int& r) {
        r = 7;
        return base;
    };
    const int got = swap_in(base);
    return base == 7 ? got : 0;
}

// SPEC: CONSTRUCT-078, EXPR-029
verified int aliased_capture(int x)
    expects (x >= 0 && x < 100)
    ensures (result == 2)
{
    int a = x;
    auto both = [&a](int& b) {
        a = 1;
        b = 2;
        return a;
    };
    return both(a);
}

// `this`, captured, is the caller's implicit object.
// SPEC: CONSTRUCT-078, CONTRACT-009
struct Account {
    int balance;

    verified int peek() const
        expects (balance >= 0 && balance < 100)
        ensures (result == balance + 1)
    {
        auto next = [this]() {
            return balance + 1;
        };
        return next();
    }

    verified void deposit(int amount)
        expects (amount >= 0 && amount <= 1000 && balance >= 0 && balance <= 1000000)
        ensures (balance == old(balance) + amount)
    {
        auto add = [this](int v) {
            balance = balance + v;
        };
        add(amount);
    }
};

// ---- calls ---------------------------------------------------------------------

// A generic lambda's call runs the specialization Clang instantiated for it.
// SPEC: COVERAGE-072, CONSTRUCT-078
verified int generic(int x)
    expects (x >= 0 && x < 100)
    ensures (result == 2 * x)
{
    auto twice = [](auto v) {
        return v + v;
    };
    return twice(x);
}

// SPEC: COVERAGE-072, TEMPLATE-004
verified int variadic(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + x + 1)
{
    auto sum = [](auto... values) {
        return (values + ...);
    };
    return sum(x, x, 1);
}

// A lambda called where it is written is created there.
// SPEC: CONSTRUCT-078
verified int immediately_invoked(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x * 3)
{
    return [x]() {
        return x * 3;
    }();
}

// A default argument is evaluated where the call stands.
// SPEC: CONSTRUCT-078, R.16
verified int defaulted(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 3)
{
    auto plus = [](int v, int w = 3) {
        return v + w;
    };
    return plus(x);
}

// The value a lambda returns is converted to its declared result type.
// SPEC: CONSTRUCT-078, ARITH-008
verified long widened(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto widen = [](int v) -> long {
        return v;
    };
    return widen(x);
}

// A refined parameter is owed where the call binds it, and a refined result
// where the body returns it.
// SPEC: CONSTRUCT-078, REFINEOBL-002
type Positive = int where (self > 0);

verified int refined(int x)
    expects (x > 0 && x < 100)
    ensures (result > 0)
{
    auto keep = [](Positive v) -> Positive {
        return v;
    };
    return keep(x);
}

// A lambda's body may branch and return early, and one returning nothing ends
// where its body does.
// SPEC: CONSTRUCT-078, STMT-001
verified int magnitude(int x)
    expects (x >= -100 && x < 100)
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

// SPEC: CONSTRUCT-078
verified int early_void(int x)
    expects (x >= 0 && x < 100)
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

// A reference parameter binds the storage its argument names.
// SPEC: CONSTRUCT-078
verified void bumped(int& out)
    expects (out >= 0 && out < 100)
    ensures (out == old(out) + 1)
{
    auto bump = [](int& v) {
        v = v + 1;
    };
    bump(out);
}

// A call whose value is discarded still writes; one assigned to what it writes
// is followed by the assignment (C++17 [expr.ass]).
// SPEC: CONSTRUCT-078, EXPR-002
verified int assigned_over(int x)
    expects (x >= 0 && x < 100)
    ensures (result == 7)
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

// A call in a call's argument runs first.
// SPEC: CONSTRUCT-078
verified int nested_calls(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 2)
{
    auto next = [](int v) {
        return v + 1;
    };
    return next(next(x));
}

// A verified function a lambda's body calls owes its precondition there.
// SPEC: CONSTRUCT-078, CALL-001
verified int positive(int v)
    expects (v > 0)
    ensures (result == v)
{
    return v;
}

// SPEC: CONSTRUCT-078, CALL-001
verified int through_callee(int x)
    expects (x > 0 && x < 100)
    ensures (result == x)
{
    auto call = [](int v) {
        return positive(v);
    };
    return call(x);
}

// A lambda in a lambda names what it names where it is written: its own
// copies, those of a lambda around it, a parameter of one, and a closure it
// captures by reference, which runs with its own copies.
// SPEC: CONSTRUCT-078
verified int nested_lambdas(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 2)
{
    auto outer = [x]() {
        auto inner = [x]() {
            return x + 1;
        };
        return inner() + 1;
    };
    return outer();
}

// SPEC: CONSTRUCT-078
verified int parameter_captured(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 2)
{
    auto outer = [](int a) {
        auto inner = [a]() {
            return a + 1;
        };
        return inner() + 1;
    };
    return outer(x);
}

// SPEC: CONSTRUCT-078
verified int two_copies(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + x + 10)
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

// A lambda called inside another lambda's body names what it names where it
// is written, not the copies of the lambda that calls it.
// SPEC: CONSTRUCT-078
verified int read_through_another(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + x + 10)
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

// A lambda in a verified template is verified in each specialization.
// SPEC: CONSTRUCT-078, TEMPLATE-001
template <typename T>
verified T successor(T x)
    expects (x < 100)
    ensures (result == x + 1)
{
    auto next = [x]() {
        return x + 1;
    };
    return next();
}

// ---- control -------------------------------------------------------------------

// SPEC: CONSTRUCT-078, STMT-002
verified int in_condition(int x)
    expects (x >= 0 && x < 100)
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

// SPEC: CONSTRUCT-078, STMT-002
verified int closure_in_branches(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 1)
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

// What a call in a loop writes is carried by the loop, and a copy made before
// it keeps its value through it.
// SPEC: CONSTRUCT-078, LOOP-005
verified unsigned counted(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned count = 0u;
    auto step = [&count]() {
        count = count + 1u;
    };
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && count == i)
        decreases (n - i)
    {
        step();
    }
    return count;
}

// SPEC: CONSTRUCT-078, LOOP-005
verified int copied_before_loop(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    int base = x;
    auto read = [base]() {
        return base;
    };
    int seen = 0;
    for (unsigned i = 0u; i < 3u; ++i)
        invariant (i <= 3u && base == x + static_cast<int>(i) && (i == 0u || seen == x))
        decreases (3u - i)
    {
        base = base + 1;
        seen = read();
    }
    return seen;
}

// SPEC: CONSTRUCT-078, LOOP-005
verified int created_in_loop(unsigned n)
    expects (n < 100u)
    ensures (result == static_cast<int>(n))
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

// An element a lambda writes through a container it captures by reference
// is a write of the loop that calls it, and owes its bounds there.
// SPEC: CONSTRUCT-078, LOOP-005, STDOBL-014
verified unsigned marked_in_loop(unsigned n)
    expects (n < 3u)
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

// A call in a loop's condition and in its increment runs at each test and
// each step, its writes included.
// SPEC: CONSTRUCT-078, LOOP-005
verified unsigned stepped_condition(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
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

// SPEC: CONSTRUCT-078, LOOP-005
verified unsigned stepped_increment(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    auto next = [](unsigned v) {
        return v + 1u;
    };
    unsigned i = 0u;
    for (; i < n; i = next(i))
        invariant (i <= n)
        decreases (n - i)
    {
    }
    return i;
}

// A container a lambda grows in a loop is one the loop carries: its length at
// the head is the invariant's, not the length before the loop.
// SPEC: CONSTRUCT-078, LOOP-005, STDMODEL-010
verified std::size_t pushed_in_loop(unsigned n)
    expects (n < 4u)
    ensures (result == n)
{
    std::vector<unsigned> values;
    auto add = [&values]() {
        values.push_back(1u);
    };
    unsigned i = 0u;
    while (i < n)
        invariant (values.size() == i && i <= n)
        decreases (n - i)
    {
        add();
        ++i;
    }
    return values.size();
}

int main() {
    Account account{3};
    const int peeked = account.peek();
    account.deposit(5);
    int out = 4;
    bumped(out);
    const bool captures = copied_before_write(3) == 4 && referenced_after_write(3) == 51 && written_twice(3) == 5 &&
                          capture_defaults(3) == 7 && mixed_defaults(3) == 5 && init_captured(3) == 13 &&
                          shadowing_init(3) == 4 && reference_to_copy(3) == 3 && copy_beside_reference(3) == 3 &&
                          aliased_capture(3) == 2 && peeked == 4 && account.balance == 8;
    const bool calls = generic(3) == 6 && variadic(3) == 7 && immediately_invoked(3) == 9 && defaulted(3) == 6 &&
                       widened(3) == 3 && refined(3) == 3 && magnitude(-3) == 3 && early_void(3) == 3 && out == 5 &&
                       assigned_over(3) == 7 && nested_calls(3) == 5 && through_callee(3) == 3 &&
                       nested_lambdas(3) == 5 && parameter_captured(3) == 5 && two_copies(3) == 16 &&
                       read_through_another(3) == 16 && successor(3) == 4 && successor(3u) == 4u;
    const bool control = in_condition(3) == 1 && closure_in_branches(3) == 4 && closure_in_branches(60) == 61 &&
                         counted(3u) == 3u && copied_before_loop(3) == 3 && created_in_loop(3u) == 3 &&
                         marked_in_loop(2u) == 2u && stepped_condition(3u) == 4u && stepped_increment(3u) == 3u &&
                         pushed_in_loop(3u) == 3u;
    return captures && calls && control ? 0 : 1;
}
