// SPEC: ARITH-008, DECLCOVER-007, DECLCOVER-008, 20.1
// Conversions to and from an enumeration, as C++ defines each ([dcl.enum],
// [conv.prom], [expr.static.cast]). An unscoped enumeration without a fixed
// underlying type holds the values of the narrowest integer type that holds
// its enumerators, signed where one is negative: `Phase` holds 0 to 3 and
// `Balance` -2 to 1. A value of one converts to an integer type as that
// value, and to `bool` as whether it is nonzero; an integer cast to one owes
// that its value is one of them. An enumeration whose underlying type is
// fixed holds every value of that type, and a cast to it is the integral
// conversion to that type; a cast of any enumeration's value to an integer
// type is that value converted.
// The refused counterparts are driven by `negative/unscoped_enumerations.sh`.

#include <cstdio>

enum Phase { idle, busy, done };
enum Balance { owed = -1, even = 0, ahead = 1 };
enum Byte : unsigned char { empty = 0, full = 255 };
enum Code : unsigned { none = 0u, some = 1u };
enum class Mode : unsigned { off = 0u, on = 1u };

struct Task {
    Phase phase;
    unsigned spent;
};

// A bit-field at least as wide as `Phase`'s values holds every one of them.
struct Packed {
    Phase phase : 4;
    unsigned rest : 4;
};

// A value of `Phase` is one of 0 to 3, so it converts to `int` and is below 4.
verified int code_of(Phase phase)
    ensures (result >= 0 && result <= 3)
{
    return phase;
}

// A value an enumerator does not name is still one of the enumeration's.
verified Phase unnamed(int code)
    expects (code == 3)
    ensures (static_cast<int>(result) == 3)
{
    return static_cast<Phase>(code);
}

verified Phase phase_of(int code)
    expects (code >= 0 && code <= 2)
    ensures (static_cast<int>(result) == code)
{
    return static_cast<Phase>(code);
}

verified Balance balance_of(int difference)
    expects (difference >= -2 && difference <= 1)
    ensures (static_cast<int>(result) == difference)
{
    return static_cast<Balance>(difference);
}

verified long long widened(Balance balance)
    ensures (result >= -2 && result <= 1)
{
    return static_cast<long long>(balance);
}

// A comparison promotes both sides to `int`.
verified unsigned finished(Phase phase)
    ensures (result == (phase == done ? 1u : 0u))
{
    if (phase == done) {
        return 1u;
    }
    return 0u;
}

// A value converts to `bool` as whether it is nonzero.
verified bool started(Phase phase)
    ensures (result == (phase != idle))
{
    return phase;
}

// A member of the enumeration's type holds its values too.
verified int task_code(Task task)
    ensures (result <= 3)
{
    return task.phase;
}

verified int packed_code(Packed packed)
    ensures (result <= 3)
{
    return packed.phase;
}

// A fixed underlying type holds every value of it, named or not.
verified Code coded(unsigned raw)
    expects (raw == 300u)
    ensures (static_cast<unsigned>(result) == 300u)
{
    return static_cast<Code>(raw);
}

// A fixed underlying type holds every value of it: a cast to it is the
// integral conversion to that type, which reduces 300 modulo 256.
verified Byte reduced(int raw)
    expects (raw == 300)
    ensures (static_cast<int>(result) == 44)
{
    return static_cast<Byte>(raw);
}

// A scoped enumeration's value cast to a narrower type is its value
// converted, which reduces 257 modulo 256.
verified unsigned char narrowed(Mode mode)
    expects (static_cast<unsigned>(mode) == 257u)
    ensures (result == 1)
{
    return static_cast<unsigned char>(mode);
}

int main() {
    Task task{busy, 4u};
    Packed packed{done, 1u};
    std::printf("%d %d %d %d %d %lld\n", code_of(done), static_cast<int>(unnamed(3)), static_cast<int>(phase_of(2)),
                static_cast<int>(balance_of(-2)), static_cast<int>(balance_of(1)), widened(owed));
    std::printf("%u %u %d %d %d %d\n", finished(done), finished(busy), started(idle) ? 1 : 0, started(busy) ? 1 : 0,
                task_code(task), static_cast<int>(reduced(300)));
    std::printf("%d %d %u\n", static_cast<int>(narrowed(static_cast<Mode>(257u))), packed_code(packed),
                static_cast<unsigned>(coded(300u)));
    return 0;
}
