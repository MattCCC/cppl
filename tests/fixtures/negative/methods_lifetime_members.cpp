// SPEC: CONTRACT-011, CONTRACT-012, CLASS-004, CLASS-005, CLASS-015
// A constructor begins its object's lifetime and is verified as the
// initialization of its members. A destructor ends it, and is verified too, but
// its postcondition holds where the object is dead: one reading a member as
// though it were alive is refused rather than checked against a model of an
// object that no longer is. `old(value)`, its value on entry, it may read.
struct Zero {
    unsigned value;

    verified Zero()
        ensures (value == 0u)
        : value(0u)
    {
    }

    verified ~Zero()
        ensures (value == 0u)
    {
    }
};

int main() {
    return 0;
}
