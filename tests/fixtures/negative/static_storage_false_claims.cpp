// Twins of fixtures/static_storage.cpp: each claims a constant of static
// storage or a thread-local local holds another value than the one C++ gives
// it (SPEC.md CONSTRUCT-106, CONSTRUCT-107, CONSTRUCT-108).

enum class Mode { off, on };

constexpr unsigned kLimit = 10u;

// The factor claimed to be four.
verified unsigned scaled(unsigned x)
    expects (x < 100u)
    ensures (result == x * 4u)
{
    static constexpr unsigned factor = 3u;
    return x * factor;
}

// The mode claimed to be off.
verified bool enabled()
    ensures (!result)
{
    static constexpr Mode mode = Mode::on;
    return mode == Mode::on;
}

// The limit claimed to be nine.
verified unsigned limited(unsigned x)
    expects (x < kLimit)
    ensures (result < 9u)
{
    return x;
}

// The lambda's step claimed to be eight.
verified int stepped(int x)
    expects (x < 100)
    ensures (result == x + 8)
{
    auto add = [](int v) {
        static constexpr int step = 7;
        return v + step;
    };
    return add(x);
}

// The loop's step claimed to be three.
verified unsigned summed(unsigned n)
    expects (n < 10u)
    ensures (result == n * 2u)
{
    unsigned total = 0u;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && total == i * 3u)
        decreases (n - i)
    {
        static constexpr unsigned two = 2u;
        total = total + two;
        ++i;
    }
    return total;
}

// The shift claimed to be four.
verified int shifted(int x)
    expects (x > -100 && x < 100)
    ensures (result == x - 4)
{
    static const int shift = -5;
    return x + shift;
}

// The counter claimed to step by two.
verified unsigned counted(unsigned x)
    expects (x < 100u)
    ensures (result == x + 2u)
{
    thread_local unsigned calls = 0u;
    calls = x;
    ++calls;
    return calls;
}

// The value an earlier call left claimed to be the initializer's.
verified unsigned halved()
    ensures (result == 3u)
{
    static thread_local unsigned last = 7u;
    last = (last) / 2u;
    return last;
}

// The mode claimed still off.
verified bool switched_on()
    ensures (!result)
{
    thread_local Mode mode;
    mode = Mode::on;
    return mode == Mode::on;
}

// The count claimed to rise.
verified int counted_down(int n)
    expects (n >= 0 && n < 10)
    ensures (result == n)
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
    return scaled(2u) == 6u ? 0 : 1;
}
