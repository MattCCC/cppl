// SPEC: CONTRACT-011, CONTRACT-012, CLASS-004, CLASS-005, CLASS-015
// A constructor begins its object's lifetime and is verified as the
// initialization of its members. A destructor ends it, which the receiver model
// does not follow, so a contract on one is refused rather than checked against a
// model of an object that is no longer live.
struct Zero {
    unsigned value;

    verified Zero()
        ensures (value == 0u)
        : value(0u)
    {
    }

    verified ~Zero()
        ensures (true)
    {
    }
};

int main() {
    return 0;
}
