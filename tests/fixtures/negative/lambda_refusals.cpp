// What this implementation does not model of a lambda in a verified body,
// each refused by name by tests/negative/lambdas.sh rather than passed over
// (SPEC.md EXPR-029, CONSTRUCT-078).

#include <algorithm>
#include <array>
#include <functional>
#include <vector>

int observed(int v) {
    return v;
}

template <typename F> int apply(F function) {
    return function();
}

struct Pair {
    int a;
    int b;
};

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
        ensures (old(held) == 0u);
};

Lock::~Lock() {}

// The two calls can update the closure in either order.
verified int mutable_lambda(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 1)
{
    auto next = [x]() mutable {
        x = x + 1;
        return x;
    };
    return next() - next();
}

// A closure stored, passed, or passed to itself may be called where what it
// captured no longer exists, or recursively.
verified int copied_closure(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto same = [x]() {
        return x;
    };
    static auto other = same;
    return other();
}

verified int passed_closure(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto same = [x]() {
        return x;
    };
    return apply(same);
}

verified int recursive_closure(int x)
    expects (x >= 0 && x < 10)
    ensures (result == x)
{
    auto count = [](auto self, int n) -> int {
        return n == 0 ? 0 : 1 + self(self, n - 1);
    };
    return count(count, x);
}

// A closure an unsafe block names.
verified int unsafe_call(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto same = [x]() {
        return x;
    };
    int y = 0;
    unsafe {
        y = same();
    }
    return y;
}

// A closure returned from a lambda.
verified int returned_closure(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto make = [x]() {
        return [x]() {
            return x;
        };
    };
    return make()();
}

// Captures not modeled: a reference to an element a value selects, an initializer
// that calls a function, for one or a pack, and a copy of a `mutable` member.
verified int reference_init_capture(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    int cells[2]{x, x};
    auto read = [&r = cells[x % 2]]() {
        return r;
    };
    return read();
}

verified int acting_init_capture(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto read = [n = observed(x)]() {
        return n;
    };
    return read();
}

struct Counter {
    mutable int value;

    verified int peek() const
        expects (value >= 0 && value < 100)
        ensures (result == value)
    {
        auto read = [*this]() {
            return value;
        };
        return read();
    }
};

template <typename... Values>
verified int pack_capture(Values... values)
    ensures (result >= 0)
{
    auto count = [... held = observed(values)]() {
        return static_cast<int>(sizeof...(held));
    };
    return count();
}

// A copy of an object named by a reference local.
verified int aliased_class_copy(Pair pair)
    expects (pair.a == 1)
    ensures (result == 1)
{
    Pair& alias = pair;
    auto first = [alias]() {
        return alias.a;
    };
    return first();
}

// A copy of a variable that may not hold a value yet.
verified int uninitialized_copy(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    int y;
    auto read = [y]() {
        return y;
    };
    y = x;
    return read();
}

// A reference to an array, whose elements an index that is a term also names.
verified int array_reference(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto first = [](int (&cells)[2]) {
        return cells[0];
    };
    int cells[2] = {x, 0};
    return first(cells);
}

// A reference returned.
verified int reference_result(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    int t = x;
    auto name = [&t]() -> int& {
        return t;
    };
    return name();
}

// What a parameter binds by reference is written where the body runs, in an
// order C++ does not fix; and a `switch` a body leaves by its end.
verified unsigned written_argument(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 1u)
{
    auto bump = [](unsigned& n) {
        n = n + 1u;
        return n;
    };
    unsigned total = x;
    // The right operand may be read before the call's write of 'total' or
    // after it.
    return bump(total) + total;
}

verified int switching_body(int x)
    expects (x >= 0 && x < 100)
    ensures (result >= 0)
{
    auto pick = [](int v) {
        switch (v) {
            case 0:
                return 1;
            default:
                break;
        }
    };
    return pick(x);
}

verified int throwing_body(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto check = [](int v) {
        if (v < 0) {
            throw 1;
        }
        return v;
    };
    return check(x);
}

verified int jumping_body(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto same = [](int v) {
        goto done;
done:
        return v;
    };
    return same(x);
}

verified int unsafe_body(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto same = [](int v) {
        unsafe {
            v = v + 0;
        }
        return v;
    };
    return same(x);
}

// A C variadic call operator.
verified int c_variadic(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto first = [](int v, ...) {
        return v;
    };
    return first(x, 1);
}

// A private init-capture changed before it is read, or a call with an
// argument that writes.
verified int invoked_init_capture(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    return [n = x]() mutable {
        return ++n;
    }();
}

verified int invoked_writing_argument(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 1)
{
    int t = x;
    return [](int v) {
        return v;
    }(++t);
}

// A body that calls a function, beside another call in an order C++ does not
// fix.
verified int unbounded_beside_call(int x)
    expects (x > 0 && x < 100)
    ensures (result == x + x)
{
    auto call = [](int v) {
        return observed(v);
    };
    return call(x) + observed(x);
}

// A body that reaches its end without the value it owes.
verified int missing_return(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    auto pick = [](int v) -> int {
        if (v >= 0) {
            return v;
        }
    };
    return pick(x);
}

// The conditional call is nested beside another operand.
verified bool conditional_operand(int x)
    expects (x >= 0 && x < 100)
    ensures (result)
{
    auto small = [](int v) {
        return v < 100;
    };
    return (x >= 0 && small(x)) == (x >= 0);
}

// A call whose write an unsequenced read of the same expression meets.
verified int unsequenced_write(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + x + 1)
{
    int total = x;
    auto bump = [&total]() {
        total = total + 1;
        return 0;
    };
    return bump() + total + x;
}

// Destructors around a call or in its body.
verified unsigned destroyed_around(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Lock lock{0u};
    auto same = [](unsigned v) {
        return v;
    };
    return same(x);
}

verified unsigned destroyed_inside(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    auto same = [](unsigned v) {
        Lock lock{0u};
        return v;
    };
    return same(x);
}

// A reference parameter's default binds storage the call does not name.
int shared = 3;

verified int defaulted_reference(int x)
    expects (x >= 0 && x < 100)
    ensures (result == 3)
{
    auto read = [](const int& v = shared) {
        return v;
    };
    return read();
}

// A specification: a clause, and the definition of a `pure` function a clause
// calls.
verified int clause_lambda(int x)
    expects (x >= 0 && x < 100)
    ensures ([](int v) {
    return v >= 0;
}(result))
{
    return x;
}

pure int identity(int v) {
    auto same = [](int w) {
        return w;
    };
    return same(v);
}

verified int pure_lambda(int x)
    expects (x >= 0 && x < 100)
    ensures (result == identity(x))
{
    return x;
}

// The standard library's callables and algorithms.
verified int std_algorithm(int x)
    expects (x >= 0 && x < 100)
    ensures (result >= 0)
{
    std::array<int, 3> values{x, 1, 2};
    return static_cast<int>(std::count_if(values.begin(), values.end(), [](int v) { return v > 0; }));
}

verified int std_function(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    std::function<int(int)> same = [](int v) {
        return v;
    };
    return same(x);
}

// An object copied, and reached besides by a reference to the object itself.
verified int copied_and_aliased(Pair pair)
    expects (pair.a == 1)
    ensures (result == 2)
{
    Pair& alias = pair;
    auto both = [pair, &alias]() {
        return pair.a + alias.a;
    };
    return both();
}

// A container copied.
verified std::size_t copied_container(int x)
    expects (x >= 0)
    ensures (result == 1u)
{
    std::vector<int> cells;
    cells.push_back(x);
    auto length = [cells]() {
        return cells.size();
    };
    return length();
}

// An object copied, and reached besides by an init-capture bound to it.
verified int copied_and_bound(Pair pair)
    expects (pair.a == 1)
    ensures (result == 2)
{
    auto both = [pair, &whole = pair]() {
        return pair.a + whole.a;
    };
    return both();
}

// What a lambda inside the called one binds a reference capture to is reached
// by the call, and so is unsequenced with a write of it beside the call.
verified unsigned reached_by_inner_capture(unsigned start)
    expects (start < 100u)
    ensures (result == start + 5u)
{
    unsigned x = start;
    auto outer = [&] {
        auto inner = [&y = x] {
            return y;
        };
        return inner();
    };
    return outer() + (x = 5u);
}

// A reference the lambda declares for itself names a variable outside it, so
// a call reaches that variable: a write of it beside the call is unsequenced.
verified unsigned reached_by_own_reference(unsigned start)
    expects (start < 100u)
    ensures (result == start + 5u)
{
    unsigned x = start;
    auto read = [&r = x] {
        return r;
    };
    return read() + (x = 5u);
}

// A result of a type no lambda is modeled to return, named as the lambda's.
verified unsigned unmodeled_result(unsigned x)
    ensures (result == x)
{
    auto wide = []() -> long double {
        return 1.0L;
    };
    return wide() > 0.0L ? x : 0u;
}

int main() {
    return pack_capture(1, 2) >= 0 ? 0 : 1;
}
