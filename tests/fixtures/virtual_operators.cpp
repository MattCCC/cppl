// SPEC: CONTRACT-014, CLASS-006, CLASS-016, CLASS-017, CLASS-020, CLASS-021, BOUNDARYEX-007
// Virtual `operator()` and `operator[]` called as operators, `b(x)` and `b[i]`.
// Such a call runs the override the object's dynamic type selects, and is
// verified from the contract of the function it resolves to, like the same call
// by its name: through a reference, through a pointer, on the object a member
// function runs on, as the argument of another call and as the index of an
// array. A final class or function, an object whose dynamic type is shown and a
// call that names a class by qualification leave one function to run, and an
// operator that is not virtual, a closure and a function object have but one.
#include <cstdio>

namespace {

// An interface: contracts and no bodies.
struct Meter {
    virtual ~Meter() = default;

    virtual verified unsigned operator()(unsigned value) const
        expects (value < 100u)
        ensures (result <= value + 1u) = 0;

    virtual verified unsigned operator[](unsigned index) const
        ensures (result <= 3u) = 0;

    // The operator on the object a member function runs on is dispatched too.
    verified unsigned both(unsigned value) const
        expects (value < 100u)
        ensures (result <= value + 4u)
    {
        return (*this)(value) + (*this)[value];
    }
};

struct Exact final : Meter {
    verified unsigned operator()(unsigned value) const override
        ensures (result == value)
    {
        return value;
    }

    verified unsigned operator[](unsigned index) const override
        ensures (result == 0u)
    {
        return 0u;
    }
};

struct Upper final : Meter {
    verified unsigned operator()(unsigned value) const override
        expects (value < 1000u)
        ensures (result == value + 1u)
    {
        return value + 1u;
    }

    verified unsigned operator[](unsigned index) const override
        ensures (result == index % 4u)
    {
        return index % 4u;
    }
};

verified unsigned through_reference(const Meter& meter, unsigned value)
    expects (value < 100u)
    ensures (result <= value + 1u)
{
    return meter(value);
}

verified unsigned through_pointer(const Meter* meter, unsigned value)
    expects (readable(meter) && value < 100u)
    ensures (result <= value + 1u)
{
    return (*meter)(value);
}

// The value of one call is the argument of the next.
verified unsigned twice(const Meter& meter, unsigned value)
    expects (value < 99u)
    ensures (result <= value + 2u)
{
    return meter(meter(value));
}

// The value of a subscript is the index of an array.
verified unsigned chosen(const Meter& meter, unsigned index)
    ensures (result >= 10u && result <= 13u)
{
    const unsigned values[4] = {10u, 11u, 12u, 13u};
    return values[meter[index]];
}

// Through a final class no other function can run.
verified unsigned through_final(const Upper& upper)
    ensures (result == 9u)
{
    return upper(7u) + upper[5u];
}

} // namespace

// Another unit may override in a class derived from one of external linkage,
// so a call through a reference is verified only where the function is final.
struct Scale {
    unsigned factor = 2u;

    virtual ~Scale() = default;

    virtual verified unsigned operator()(unsigned value) const
        expects (value <= 1000u && factor <= 10u)
        ensures (result == value * factor)
    {
        return value * factor;
    }

    virtual verified unsigned operator[](unsigned index) const final
        ensures (result == index % 8u)
    {
        return index % 8u;
    }
};

// The dynamic type of a parameter by value is its own.
verified unsigned by_value(Scale scale)
    expects (scale.factor == 3u)
    ensures (result == 21u)
{
    return scale(7u);
}

verified unsigned local_object()
    ensures (result == 10u)
{
    const Scale scale;
    return scale(5u);
}

verified unsigned final_function(const Scale& scale)
    ensures (result == 1u)
{
    return scale[9u];
}

// Qualified, the call runs the function it names.
verified unsigned qualified(const Scale& scale)
    expects (scale.factor == 4u)
    ensures (result == 12u)
{
    return scale.Scale::operator()(3u);
}

// Operators that are not virtual, and closures.
struct Adder {
    unsigned step = 3u;

    verified unsigned operator()(unsigned value) const
        expects (value < 100u && step < 100u)
        ensures (result == value + step)
    {
        return value + step;
    }

    verified unsigned operator[](unsigned index) const
        ensures (result == index)
    {
        return index;
    }
};

verified unsigned not_virtual(const Adder& adder)
    expects (adder.step == 5u)
    ensures (result == 13u)
{
    const auto one_more = [](unsigned value) {
        return value + 1u;
    };
    return adder(5u) + adder[2u] + one_more(0u);
}

#if __cplusplus >= 202302L
// C++23: a static call operator has no object to dispatch on, and a subscript
// may take several indices.
struct Constant {
    static verified unsigned operator()(unsigned value)
        ensures (result == value)
    {
        return value;
    }
};

struct Grid {
    virtual ~Grid() = default;

    virtual verified unsigned operator[](unsigned row, unsigned column) const final
        expects (row < 4u && column < 4u)
        ensures (result == row * 4u + column)
    {
        return row * 4u + column;
    }
};

verified unsigned later_standards(const Grid& grid)
    ensures (result == 13u)
{
    const Constant constant;
    return constant(6u) + grid[1u, 3u];
}
#else
struct Grid {};

verified unsigned later_standards(const Grid&)
    ensures (result == 13u)
{
    return 13u;
}
#endif

int main() {
    const Exact exact;
    const Upper upper;
    std::printf("%u %u %u %u\n", through_reference(exact, 5u), through_reference(upper, 5u),
                through_pointer(&exact, 6u), through_pointer(&upper, 6u));
    std::printf("%u %u %u %u\n", twice(exact, 7u), twice(upper, 7u), chosen(exact, 6u), chosen(upper, 6u));
    std::printf("%u %u %u\n", exact.both(3u), upper.both(3u), through_final(upper));

    Scale three;
    three.factor = 3u;
    Scale four;
    four.factor = 4u;
    std::printf("%u %u %u %u\n", by_value(three), local_object(), final_function(four), qualified(four));

    Adder adder;
    adder.step = 5u;
    std::printf("%u %u\n", not_virtual(adder), later_standards(Grid{}));
    return 0;
}
