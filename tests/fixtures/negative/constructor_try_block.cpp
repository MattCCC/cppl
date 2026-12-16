// SPEC: EXCEPT-001, CLASS-015
// The handlers of a constructor's function-try-block also catch what its
// mem-initializers throw, run after the members of its object are destroyed,
// and throw the exception again where they end.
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
