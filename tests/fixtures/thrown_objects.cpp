// SPEC: EXCEPT-001, EXCEPTCONCUR-001, EXCEPTCONCUR-007, EXCEPTCONCUR-008
// An exception object whose making runs no code of the program's is thrown
// whatever its class: one without data members, one deriving from a standard
// exception class, made from nothing or from the text its base takes. A handler
// of a class the object does not derive from is passed.
#include <cstdio>
#include <exception>
#include <new>
#include <stdexcept>

struct NotFound {};

struct Malformed : std::runtime_error {
    using std::runtime_error::runtime_error;
};

struct Cancelled : std::exception {
    int code = 4;

    const char* what() const noexcept override {
        return "cancelled";
    }
};

verified unsigned found(unsigned value)
    ensures (result == value && result <= 8u)
{
    if (value > 8u) {
        throw NotFound{};
    }
    return value;
}

verified unsigned parsed(unsigned value)
    ensures (result == value && result <= 8u)
{
    if (value > 8u) {
        throw Malformed("large");
    }
    return value;
}

verified unsigned waited(unsigned value)
    ensures (result == value && result <= 8u && result != 3u)
{
    if (value > 8u) {
        throw Cancelled();
    }
    if (value == 3u) {
        throw std::bad_alloc();
    }
    return value;
}

verified unsigned matched(unsigned value)
    ensures (result == value || result == 1u)
{
    try {
        if (value > 8u) {
            throw NotFound{};
        }
    } catch (int) {
        return 2u;
    } catch (const std::exception&) {
        return 3u;
    } catch (const NotFound&) {
        return 1u;
    }
    return value;
}

verified unsigned handled(unsigned value)
    ensures (result == value || result == 1u)
{
    try {
        if (value > 8u) {
            throw std::out_of_range("large");
        }
    } catch (const NotFound&) {
        // Building the message can throw before the intended exception exists.
        return 1u;
    } catch (const std::logic_error&) {
        return 1u;
    } catch (const std::bad_alloc&) {
        return 1u;
    }
    return value;
}

int main() {
    unsigned caught = matched(2u) + matched(9u) + handled(2u) + handled(9u);
    try {
        caught += found(1u) + parsed(1u) + waited(1u);
        caught += parsed(9u);
    } catch (const std::runtime_error&) {
        caught += 10u;
    }
    try {
        caught += waited(9u);
    } catch (const Cancelled& cancelled) {
        caught += static_cast<unsigned>(cancelled.code);
    }
    std::printf("%u\n", caught);
    return caught == 23u ? 0 : 1;
}
