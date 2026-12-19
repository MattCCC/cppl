// SPEC: EXCEPT-001, EXCEPT-002, EXCEPTCONCUR-001, EXCEPTCONCUR-002,
// EXCEPTCONCUR-003, EXCEPTCONCUR-004, EXCEPTCONCUR-005, EXCEPTCONCUR-007,
// EXCEPTCONCUR-008, EXCEPTCONCUR-009, CONSTRUCT-103, EXPR-015, EXPR-020.
#include <initializer_list>
#include <stdexcept>

constexpr bool can_fail = true;

verified int positive(int x) noexcept(!can_fail)
    ensures (result >= 0)
{
    return x >= 0 ? x : throw x;
}

verified unsigned exact(unsigned x) noexcept(sizeof(unsigned) > 0)
    ensures (result == x)
{
    try {
        return x == 0u ? throw x : x;
    } catch (unsigned code) {
        return code;
    }
}

verified unsigned typed(unsigned x)
    ensures (result == x)
{
    try {
        const unsigned y = x == 1u ? throw x : (x == 2u ? throw x : x);
        return y;
    } catch (int) {
        return 42u;
    } catch (unsigned code) {
        return code;
    }
}

// The callee without a noexcept specification has no escaping edge.
verified unsigned calls_typed(unsigned x) noexcept
    ensures (result == x)
{
    return typed(x);
}

verified unsigned assigned(unsigned x)
    ensures (result == x)
{
    unsigned y = 0u;
    try {
        y = x > 8u ? throw x : x;
    } catch (unsigned code) {
        return y + code;
    }
    return y;
}

verified unsigned sequenced(bool stop)
    ensures (result == 1u)
{
    unsigned count = 0u;
    try {
        return (++count, stop ? throw count : count);
    } catch (unsigned code) {
        return code;
    }
}

verified bool short_circuit(bool proceed, bool stop)
    ensures (result == proceed)
{
    try {
        if (proceed && (stop ? throw 1 : true)) {
            return true;
        }
    } catch (int) {
        return true;
    }
    return false;
}

verified unsigned selection(unsigned x)
    ensures (result == x)
{
    try {
        switch (x == 2u ? throw x : x) {
            case 0u:
                return 0u;
            default:
                return x;
        }
    } catch (unsigned code) {
        return code;
    }
}

verified unsigned set(unsigned& y) noexcept
    ensures (result == 3u && y == 7u)
{
    y = 7u;
    return 3u;
}

verified unsigned changed(bool stop)
    ensures (result == 10u)
{
    unsigned y = 0u;
    try {
        if (stop) {
            throw set(y);
        }
    } catch (unsigned code) {
        return code + y;
    }
    return 10u;
}

verified unsigned nested(unsigned x)
    ensures (result == x)
{
    try {
        try {
            return x != 0u ? throw x : x;
        } catch (unsigned code) {
            return code == 5u ? throw : code;
        }
    } catch (unsigned code) {
        return code;
    }
}

verified unsigned counted(unsigned limit, bool stop)
    ensures (result <= limit)
{
    unsigned index = 0u;
    try {
        while (stop ? throw index : index < limit)
            invariant (index <= limit)
            decreases (limit - index)
        {
            ++index;
        }
    } catch (unsigned code) {
        return code;
    }
    return index;
}

verified unsigned siblings(unsigned x, unsigned divisor, bool stop)
    expects (divisor > 0u)
    ensures (result == x / divisor + 1u)
{
    return x / divisor + (stop ? throw x : 1u);
}

verified unsigned argument(unsigned x, bool stop)
    ensures (result == x)
{
    try {
        return exact(stop ? throw x : x);
    } catch (unsigned code) {
        return code;
    }
}

verified unsigned both(bool which)
    ensures (result == 2u || result == 3u)
{
    try {
        which ? throw 2u : throw 3u;
    } catch (unsigned code) {
        return code;
    }
}

verified unsigned evaluated_once(bool stop)
    ensures (result == 1u)
{
    unsigned step = 0u;
    try {
        return ++step == 1u && stop ? throw step : step;
    } catch (unsigned code) {
        return code;
    }
}

// A standard exception is not a temporary destroyed at the end of the
// conditional. Its message construction can itself throw.
verified int standard(int x)
    ensures (result >= 0)
{
    try {
        return x >= 0 ? x : throw std::invalid_argument("negative");
    } catch (const std::invalid_argument&) {
        return 0;
    } catch (...) {
        return 1;
    }
}

template <bool Throws>
verified unsigned templated(unsigned x) noexcept(!Throws)
    ensures (result == x)
{
    if constexpr (Throws) {
        return x ? x : throw x;
    }
    return x;
}

verified unsigned instantiated(unsigned x) noexcept
    ensures (result == x)
{
    return templated<false>(x);
}

int main() {
    if (standard(-1) != 0 || standard(10) != 10 || instantiated(0u) != 0u || templated<true>(1u) != 1u)
        return 10;
    try {
        positive(-2);
        return 1;
    } catch (int code) {
        if (code != -2 || positive(3) != 3)
            return 2;
    }
    for (unsigned x = 0u; x < 12u; ++x) {
        if (exact(x) != x || calls_typed(x) != x || assigned(x) != x || selection(x) != x || nested(x) != x)
            return 3;
    }
    for (bool stop : {false, true}) {
        if (sequenced(stop) != 1u || short_circuit(false, stop) || !short_circuit(true, stop) || changed(stop) != 10u)
            return 4;
        if (counted(4u, stop) != (stop ? 0u : 4u))
            return 5;
        if (argument(7u, stop) != 7u || both(stop) != (stop ? 2u : 3u) || evaluated_once(stop) != 1u)
            return 6;
    }
    if (siblings(6u, 3u, false) != 3u)
        return 7;
    try {
        siblings(6u, 3u, true);
    } catch (unsigned x) {
        return x == 6u ? 0 : 8;
    }
    return 9;
}
