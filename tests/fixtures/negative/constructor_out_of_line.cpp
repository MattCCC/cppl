// SPEC: CONTRACT-005, CONTRACT-011
// A constructor's contract is stated where its class declares it. A
// definition outside the class inherits that contract, so `verified` and
// clauses on the definition are refused, as on any member function's.
struct Meter {
    unsigned reading;

    explicit Meter(unsigned value);
};

verified Meter::Meter(unsigned value)
    ensures (reading == value)
    : reading(value)
{
}

int main() {
    const Meter meter(2u);
    return static_cast<int>(meter.reading) - 2;
}
