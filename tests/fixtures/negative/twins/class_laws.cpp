// SPEC: LAW-005, LAW-006
// A Law declared in a class is stated of every object of it, so a premise about
// one member says nothing of another.
pure unsigned kept(unsigned x) {
    return x;
}

class Meter {
    unsigned reading_;
    unsigned limit_;

  public:
    Meter(unsigned reading, unsigned limit) : reading_(reading), limit_(limit) {}

    law reads(unsigned x)
        expects (limit_ == x)
        proves (kept(reading_) == x);
};

int main() {
    const Meter meter(7u, 9u);
    return 0;
}
