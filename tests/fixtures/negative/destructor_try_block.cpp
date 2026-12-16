// SPEC: EXCEPT-001, CLASS-015
// The handlers of a destructor's function-try-block run after the members of
// its object are destroyed and throw the exception again where they end.
struct Meter {
    unsigned reading;

    verified ~Meter()
        expects (reading == 0u)
    try {
    } catch (...) {
    }
};

int main() {
    const Meter meter{0u};
    return static_cast<int>(meter.reading);
}
