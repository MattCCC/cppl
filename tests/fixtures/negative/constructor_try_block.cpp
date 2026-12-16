// SPEC: CLASS-004, CLASS-015, EXCEPT-001, DEFINEDBEHAVIOR-026, EXCEPTCONCUR-002
// The handlers of a constructor's function-try-block run after the members of
// its object are destroyed, so one that names a member is undefined, and throw
// the exception again where they end, so `catch (...)` keeps none inside a
// constructor declared not to throw.
struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        ensures (reading == value)
    try : reading(value) {
    } catch (...) {
        reading = 0u;
    }
};

struct Quiet {
    unsigned reading;

    verified explicit Quiet(unsigned value) noexcept
        ensures (reading == value)
    try : reading(value) {
        if (value > 10u) {
            throw 1;
        }
    } catch (...) {
    }
};

int main() {
    const Meter meter(1u);
    const Quiet quiet(1u);
    return static_cast<int>(meter.reading - quiet.reading);
}
