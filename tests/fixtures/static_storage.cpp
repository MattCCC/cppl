// Constants of static storage and thread-local locals in verified bodies
// (SPEC.md E.19, E.20, CONCUR-002, X.106 CONSTRUCT-106, X.107 CONSTRUCT-107,
// X.108 CONSTRUCT-108).
//
// A local declared `static constexpr`, or `static const` with a literal for
// its initializer, is a constant C++ initializes before anything reads it: C++
// checks that its initializer is a constant expression, so nothing runs where
// it is declared, and every read is the value Clang computes, as a
// namespace-scope constant's is. Each function here reads one, and its twin in
// negative/static_storage_false_claims.cpp claims another value. A variable of
// static storage that is not a constant keeps its value from one call to the
// next, and any code with access to it, another thread's included, may change
// it: with no thread model, it is refused by name
// (negative/static_storage_refusals.cpp).
//
// A `thread_local` local is the one instance this thread has, which nothing
// but its own function names. Where its initializer is a literal or an
// enumerator, its address never leaves the body and the body runs no code but
// its own, nothing else reaches the instance while the body runs; what an
// earlier call left in it is not followed, so where it is declared it holds an
// arbitrary value of its type.

enum class Mode { off, on };

constexpr unsigned kLimit = 10u;

// SPEC: CONSTRUCT-106
verified unsigned scaled(unsigned x)
    expects (x < 100u)
    ensures (result == x * 3u)
{
    static constexpr unsigned factor = 3u;
    return x * factor;
}

// SPEC: CONSTRUCT-106
verified bool enabled()
    ensures (result)
{
    static constexpr Mode mode = Mode::on;
    return mode == Mode::on;
}

// SPEC: CONSTRUCT-108
verified unsigned limited(unsigned x)
    expects (x < kLimit)
    ensures (result < 10u)
{
    return x;
}

// A constant a lambda's body declares, read where the call stands.
// SPEC: CONSTRUCT-106, CONSTRUCT-078
verified int stepped(int x)
    expects (x < 100)
    ensures (result == x + 7)
{
    auto add = [](int v) {
        static constexpr int step = 7;
        return v + step;
    };
    return add(x);
}

// A constant declared in a loop's body is the same constant on every
// iteration.
// SPEC: CONSTRUCT-106, LOOP-005
verified unsigned summed(unsigned n)
    expects (n < 10u)
    ensures (result == n * 2u)
{
    unsigned total = 0u;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && total == i * 2u)
        decreases (n - i)
    {
        static constexpr unsigned two = 2u;
        total = total + two;
        ++i;
    }
    return total;
}

// A `static const` local a negated literal initializes, which C++ checks as it
// does a `constexpr` one.
// SPEC: CONSTRUCT-106
verified int shifted(int x)
    expects (x > -100 && x < 100)
    ensures (result == x - 5)
{
    static const int shift = -5;
    return x + shift;
}

// A thread-local counter, written before it is read: whatever an earlier
// call on this thread left in it, this call's value is its own.
// SPEC: CONSTRUCT-107
verified unsigned counted(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    thread_local unsigned calls = 0u;
    calls = x;
    ++calls;
    return calls;
}

// Where it is declared, only what holds of every value of its type is known
// of it: its initializer ran once, before this thread's first call. The read
// in parentheses is a read all the same.
// SPEC: CONSTRUCT-107, E.20
verified unsigned halved()
    ensures (result <= 2147483647u)
{
    static thread_local unsigned last = 7u;
    last = (last) / 2u;
    return last;
}

// One with no initializer, which C++ zero-initializes once per thread.
// SPEC: CONSTRUCT-107
verified bool switched_on()
    ensures (result)
{
    thread_local Mode mode;
    mode = Mode::on;
    return mode == Mode::on;
}

// A thread-local value a loop writes is carried by the loop.
// SPEC: CONSTRUCT-107, LOOP-005
verified int counted_down(int n)
    expects (n >= 0 && n < 10)
    ensures (result == -n)
{
    thread_local int last = -1;
    last = 0;
    int i = n;
    while (i > 0)
        invariant (i >= 0 && i <= n && last == i - n)
        decreases (static_cast<unsigned>(i))
    {
        --last;
        --i;
    }
    return last;
}

int main() {
    const bool constants =
        scaled(2u) == 6u && enabled() && limited(3u) == 3u && stepped(1) == 8 && summed(4u) == 8u && shifted(1) == -4;
    const bool thread_locals = counted(2u) == 3u && halved() <= 2147483647u && switched_on() && counted_down(3) == -3;
    return constants && thread_locals ? 0 : 1;
}
