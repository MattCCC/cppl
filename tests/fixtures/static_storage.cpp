// Constants of static storage in verified bodies (SPEC.md E.19, CONCUR-002,
// X.106 CONSTRUCT-106, X.108 CONSTRUCT-108).
//
// A local declared `static constexpr`, or `static const` with a literal for
// its initializer, is a constant C++ initializes before anything reads it: C++
// checks that its initializer is a constant expression, so nothing runs where
// it is declared, and every read is the value Clang computes, as a
// namespace-scope constant's is. Each function
// here reads one, and its twin in negative/static_storage_false_claims.cpp
// claims another value. A variable of static storage that is not a constant
// keeps its value from one call to the next, and any code with access to it,
// another thread's included, may change it: with no thread model, it is
// refused by name (negative/static_storage_refusals.cpp).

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

int main() {
    return scaled(2u) == 6u && enabled() && limited(3u) == 3u && stepped(1) == 8 && summed(4u) == 8u && shifted(1) == -4
               ? 0
               : 1;
}
