// SPEC: REFINEOBL-007, DEFINEDBEHAVIOR-010
// A refined member must satisfy its predicate when construction completes,
// and one the constructor never initializes satisfies nothing.
type Percent = unsigned where (self <= 100u);

struct Gauge {
    Percent level;
    unsigned spare;

    verified explicit Gauge(unsigned value)
        ensures (spare == value)
        : spare(value)
    {
    }
};

int main() {
    return 0;
}
