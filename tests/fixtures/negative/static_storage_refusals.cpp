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

// A thread-local static local.
verified unsigned static_thread_local(unsigned x)
    ensures (result == x)
{
    static thread_local unsigned calls = 0u;
    (void)calls;
    return x;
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
