// SPEC: EXCEPT-001, CLASS-015
// A function-try-block's handlers catch what the mem-initializers and the
// body throw, and exception handlers are not modeled.
struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        ensures (reading == value)
    try : reading(value) {
    } catch (...) {
    }
};

int main() {
    const Meter meter(1u);
    return static_cast<int>(meter.reading) - 1;
}
