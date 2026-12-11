// `virtual_functions.cpp`, erased by hand: every contract and the `verified`
// specifier removed, and nothing else changed.
#include <cstdio>

namespace {

struct Shape {
    virtual ~Shape() = default;

    virtual unsigned sides() const = 0;
};

struct Triangle final : Shape {
    unsigned sides() const override {
        return 3u;
    }
};

struct Square : Shape {
    unsigned sides() const {
        return 4u;
    }
};

unsigned through_reference(const Shape& shape) {
    return shape.sides();
}

} // namespace

struct Meter {
    virtual ~Meter() = default;

    virtual unsigned reading(unsigned value) const {
        return value;
    }
};

struct Exact final : Meter {
    unsigned reading(unsigned value) const override {
        return value + 0u;
    }
};

unsigned through_pointer(const Exact* meter, unsigned value) {
    return meter->reading(value);
}

unsigned qualified(const Meter& meter, unsigned value) {
    return meter.Meter::reading(value);
}

int main(int argc, char**) {
    const Triangle triangle;
    const Square square;
    const Meter meter;
    const Exact exact;
    const Shape& chosen = argc > 1 ? static_cast<const Shape&>(triangle) : square;
    const Meter& measured = argc > 1 ? meter : static_cast<const Meter&>(exact);
    std::printf("%u %u %u\n", through_reference(triangle), through_reference(square), through_reference(chosen));
    std::printf("%u %u %u\n", through_pointer(&exact, 6u), qualified(measured, 4u), measured.reading(8u));
    return 0;
}
