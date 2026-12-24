// SPEC: CLASS-015, CONSTRUCT-148, COVERAGE-053
// Derived-to-base conversion. A class with one non-virtual base has the base's
// members first among its own, whether or not the base declares a virtual
// function, a constructor or a member function, so a base member read or
// written through a derived object is that object's member, and the base
// subobject a conversion to a reference to the base designates is the
// object's first members, whether the conversion is implicit, at an argument,
// or written as a cast. A base handed by reference is read at the value it
// had, beside a write of the same call that cannot reach it. Every function below is proven; its refused twin
// (`negative/twins/base_conversion.cpp`) claims a derived member where a base
// member is read, and `negative/base_conversion.sh` refuses every base this
// does not model.
#include <cstdio>

struct Pair {
    unsigned low;
    unsigned high;
};

struct Triple : Pair {
    unsigned middle;
};

struct Quad : Triple {
    unsigned last;
};

verified unsigned weigh(const Pair& pair)
    expects (pair.low < 10u && pair.high < 10u)
    ensures (result == pair.high * 10u + pair.low)
{
    return pair.high * 10u + pair.low;
}

verified unsigned span(const Triple& triple)
    expects (triple.low <= triple.middle && triple.middle <= triple.high)
    ensures (result == triple.high - triple.low)
{
    return triple.high - triple.low;
}

verified unsigned read_through(const Triple& triple)
    expects (triple.low < 10u && triple.high < 10u)
    ensures (result == triple.high * 10u + triple.low + triple.middle)
{
    return weigh(triple) + triple.middle;
}

verified void write_through(Quad& quad, unsigned value)
    expects (value < 10u)
    ensures (quad.low == value && quad.high == old(quad.high) && quad.middle == old(quad.middle) &&
             quad.last == value + 1u)
{
    quad.low = value;
    quad.last = value + 1u;
}

verified unsigned cast_through(const Quad& quad)
    expects (quad.low < 10u && quad.high < 10u)
    ensures (result == 2u * (quad.high * 10u + quad.low))
{
    return weigh((const Pair&)quad) + weigh(static_cast<const Pair&>(quad));
}

verified unsigned spanned(const Quad& quad)
    expects (quad.low <= quad.middle && quad.middle <= quad.high)
    ensures (result == quad.high - quad.low)
{
    return span(quad);
}

verified unsigned built(unsigned value)
    expects (value < 10u)
    ensures (result == 30u + value)
{
    Triple triple{{1u, 3u}, value};
    return weigh(triple) + triple.middle - 1u;
}

verified unsigned defaulted(unsigned value)
    ensures (result == value)
{
    Triple triple{{value}};
    return triple.low + triple.high + triple.middle;
}

verified unsigned assigned(unsigned value)
    expects (value < 10u)
    ensures (result == value * 11u)
{
    Triple triple;
    triple.low = value;
    triple.high = value;
    triple.middle = 0u;
    return weigh(triple);
}

verified void add_into(const Pair& pair, unsigned& total)
    expects (pair.low < 10u && pair.high < 10u && total < 100u)
    ensures (total == old(total) + old(pair.low) + old(pair.high))
{
    total = total + pair.low + pair.high;
}

verified unsigned totaled(const Quad& quad)
    expects (quad.low < 10u && quad.high < 10u)
    ensures (result == quad.low + quad.high + 1u)
{
    unsigned total = 1u;
    add_into(quad, total);
    return total;
}

// A base declaring a virtual function holds its members as any base does, and a
// conversion to it reads them.
struct Dynamic {
    unsigned tag;

    virtual unsigned get() const {
        return tag;
    }
};

struct FromDynamic : Dynamic {
    unsigned extra;
};

verified unsigned dynamic(const FromDynamic& value)
    expects (value.tag < 100u && value.extra < 100u)
    ensures (result == value.tag + value.extra)
{
    return static_cast<const Dynamic&>(value).tag + value.extra;
}

// So does one whose constructor the program provides.
struct Built {
    unsigned tag;

    Built() : tag(4u) {}

    verified unsigned doubled() const
        expects (tag < 100u)
        ensures (result == 2u * tag)
    {
        return tag + tag;
    }
};

struct FromBuilt : Built {
    unsigned extra;
};

verified unsigned constructed(const FromBuilt& value)
    ensures (result == value.extra)
{
    return value.extra;
}

// A base's member function runs on the derived object's base members.
verified unsigned base_call(const FromBuilt& value)
    expects (value.tag < 100u && value.extra < 100u)
    ensures (result == 2u * value.tag + value.extra)
{
    return value.doubled() + value.extra;
}

int main() {
    Quad quad{{{1u, 7u}, 4u}, 9u};
    write_through(quad, 2u);
    std::printf("%u %u %u\n", quad.low, quad.high, quad.last);
    std::printf("%u %u %u\n", read_through(quad), cast_through(quad), spanned(quad));
    std::printf("%u %u %u %u\n", built(5u), defaulted(6u), assigned(3u), totaled(quad));
    FromDynamic polymorphic{};
    polymorphic.tag = 8u;
    polymorphic.extra = 5u;
    FromBuilt provided;
    provided.extra = 3u;
    std::printf("%u %u %u\n", dynamic(polymorphic), constructed(provided), base_call(provided));
    return 0;
}
