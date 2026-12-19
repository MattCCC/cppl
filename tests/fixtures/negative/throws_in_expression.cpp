// SPEC: EXCEPT-001, EXCEPTCONCUR-001, CONSTRUCT-103. The normal arm
// still owes its postcondition, and the thrown operand must be defined.
#include <stdexcept>

verified int checked(int x)
    ensures (result >= 0)
{
    return x >= -1 ? x : throw 1;
}

verified int overflow(int x)
    ensures (result == x)
{
    return x > 0 ? throw(x + 1) : x;
}

verified unsigned wrong_handler(unsigned x)
    ensures (result == x)
{
    try {
        return x == 0u ? x : throw x;
    } catch (unsigned code) {
        return code + 1u;
    }
}

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

verified unsigned still_held(bool stop)
    ensures (result == 0u)
{
    Lock lock{1u};
    lock.held = stop ? throw 1 : 0u;
    return 0u;
}

verified unsigned sibling(unsigned x, unsigned divisor, bool stop)
    expects (stop || divisor > 0u)
    ensures (true)
{
    // The division may run first even when the other operand throws.
    return x / divisor + (stop ? throw x : x);
}

verified unsigned unordered(unsigned x, bool stop)
    ensures (true)
{
    unsigned seen = x;
    return ++seen + (stop ? throw x : x);
}

verified unsigned discarded(unsigned x, unsigned divisor, bool stop)
    ensures (result == x)
{
    return (x / divisor, stop ? throw x : x);
}

verified unsigned reenter(unsigned x)
    ensures (result == x)
{
    try {
        try {
            return x == 0u ? throw x : x;
        } catch (unsigned code) {
            return code == 0u ? throw : code;
        }
    } catch (unsigned code) {
        return code + 1u;
    }
}

verified int wrong_type(int x) noexcept
    ensures (result == x)
{
    try {
        return x != 0 ? x : throw x;
    } catch (unsigned) {
        return 0;
    }
}

verified int thrown_by_handler(int x) noexcept
    ensures (result == x)
{
    try {
        return x != 0 ? x : throw x;
    } catch (int code) {
        throw code;
    }
}

verified int wrong_specification(int x) noexcept(sizeof(int) > 0)
    ensures (result == x)
{
    return x > 0 ? x : throw x;
}

verified int may_escape(int x) noexcept(false)
    ensures (result == x)
{
    return x > 0 ? x : throw x;
}

verified int calls_escaping(int x)
    ensures (result == x)
{
    try {
        return may_escape(x);
    } catch (...) {
        return 0;
    }
}

verified int allocating(int x)
    ensures (result >= 0)
{
    try {
        return x >= 0 ? x : throw std::invalid_argument("negative");
    } catch (const std::invalid_argument&) {
        return 0;
    } catch (...) {
        return -1;
    }
}

struct Stateful {
    ~Stateful() {}
};

verified int lifetime(int x)
    ensures (result >= 0)
{
    return x >= 0 ? x : throw Stateful{};
}

int main() {
    return 0;
}
