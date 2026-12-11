// Variables of static and thread storage a verified body does not model,
// each refused by name (SPEC.md E.19, E.20, CONCUR-002, CONSTRUCT-106,
// CONSTRUCT-107, CONSTRUCT-108).

unsigned configured = 3u;
thread_local unsigned per_thread = 4u;

struct Pair {
    int a;
    int b;
};

// A static local that is not a constant keeps its value between calls.
verified unsigned mutable_static(unsigned x)
    ensures (result == x)
{
    static unsigned calls = 0u;
    (void)calls;
    return x;
}

// `const` without `constexpr`, initialized by an expression that is not a
// literal: C++ does not check that the initializer is a constant expression.
verified unsigned const_static(unsigned x)
    expects (x < 100u)
    ensures (result == x + 3u)
{
    static const unsigned three = 1u + 2u;
    return x + three;
}

// A constant of class type.
verified int class_static()
    ensures (result == 1)
{
    static constexpr Pair pair{1, 2};
    return pair.a;
}

// A body that makes a call could run its function again before it returns.
verified unsigned helper(unsigned x)
    ensures (result == x)
{
    return x;
}

verified unsigned called_beside(unsigned x)
    ensures (result == x)
{
    thread_local unsigned calls = 0u;
    calls = helper(x);
    return calls;
}

// A thread-local local whose address is taken.
verified unsigned address_taken(unsigned x)
    ensures (result == x)
{
    thread_local unsigned calls = 0u;
    unsigned* p = &calls;
    (void)p;
    return x;
}

// One a reference is bound to.
verified unsigned reference_bound(unsigned x)
    ensures (result == x)
{
    thread_local unsigned calls = 0u;
    unsigned& r = calls;
    r = x;
    return calls;
}

// One a `const` reference is bound to.
verified unsigned const_reference_bound(unsigned x)
    ensures (result == x)
{
    thread_local unsigned calls = 0u;
    calls = x;
    const unsigned& r = calls;
    return r;
}

// One a reference is bound to through the assignment that writes it.
verified unsigned assignment_bound(unsigned x)
    ensures (result == x)
{
    thread_local unsigned calls = 0u;
    unsigned& r = (calls = x);
    return r;
}

// One initialized by an expression that is not a literal.
verified unsigned computed_initializer(unsigned x)
    ensures (result == x)
{
    thread_local unsigned calls = 2u + 3u;
    calls = x;
    return calls;
}

// One of class type.
verified int class_thread_local()
    ensures (result == 1)
{
    thread_local Pair pair{1, 2};
    return pair.a;
}

// A `volatile` one.
verified unsigned volatile_thread_local(unsigned x)
    ensures (result == x)
{
    thread_local volatile unsigned calls = 0u;
    (void)calls;
    return x;
}

// One of a refined type, whose predicate the value an earlier call left
// need not satisfy.
type Small = unsigned where (self < 10u);

verified unsigned refined_thread_local()
    ensures (result < 10u)
{
    thread_local Small last = 1u;
    return last;
}

// One a lambda's body declares.
verified unsigned lambda_thread_local(unsigned x)
    ensures (result == x)
{
    auto same = [](unsigned v) {
        thread_local unsigned seen = 0u;
        seen = v;
        return seen;
    };
    return same(x);
}

// One beside a value of class type, whose copy and destruction are calls.
verified int class_value_beside(Pair pair)
    ensures (result == pair.a)
{
    thread_local int last = 0;
    last = pair.a;
    return last;
}

// A `switch` that jumps past its declaration into its scope, where it was
// never declared on that path.
verified unsigned jumped_past(unsigned x)
    ensures (result == x)
{
    switch (x) {
        case 0u:
            thread_local unsigned last = 0u;
            last = x;
            return last;
        default:
            last = x;
            return last;
    }
}

// A pure function's value is one of its arguments alone, verified or not.
pure unsigned remembered(unsigned x) {
    thread_local unsigned last = 0u;
    last = x;
    return last;
}

verified pure unsigned recalled(unsigned x)
    ensures (result == x)
{
    thread_local unsigned last = 0u;
    last = x;
    return last;
}

// A mutable static local a lambda's body declares.
verified int lambda_static(int x)
    ensures (result == x)
{
    auto same = [](int v) {
        static int seen = 0;
        (void)seen;
        return v;
    };
    return same(x);
}

// A namespace-scope variable read, written and incremented.
verified unsigned read_global()
    ensures (result == 3u)
{
    return configured;
}

verified void write_global()
    ensures (true)
{
    configured = 4u;
}

verified unsigned incremented_global()
    ensures (true)
{
    return ++configured;
}

// A namespace-scope thread-local variable read.
verified unsigned read_thread_local()
    ensures (result == 4u)
{
    return per_thread;
}

int main() {
    return 0;
}
