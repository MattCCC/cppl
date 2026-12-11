// SPEC: REFINEOBL-007, CONTRACT-011
// A refined member owes its predicate where its mem-initializer gives it a
// value, and nothing here bounds the parameter.
type Percent = unsigned where (self <= 100u);

struct Gauge {
    Percent level;

    verified explicit Gauge(unsigned value)
        ensures (level == value)
        : level(value)
    {
    }
};

int main() {
    return 0;
}
