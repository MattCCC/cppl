// A law of a class named as evidence by a proof of that class is stated of the
// same object, so its members are supplied by no one (SPEC.md LAW-006).
pure unsigned kept(unsigned x) {
    return x;
}

class Meter {
    unsigned reading_;
    unsigned limit_;

  public:
    Meter(unsigned reading, unsigned limit) : reading_(reading), limit_(limit) {}

    law single(unsigned x)
        expects (reading_ == x)
        proves (kept(reading_) == x);

    law within(unsigned x)
        expects (reading_ == x && limit_ >= x)
        proves (kept(reading_) <= limit_);

    proof assumed(unsigned x)
        proves (reading_ == x ==> kept(reading_) == x)
    {
        assume h : reading_ == x;
        exact single(x);
    }

    proof whole(unsigned x)
        proves (reading_ == x ==> kept(reading_) == x)
    {
        exact single(x);
    }

    proof bound(unsigned x)
        proves (reading_ == x ==> limit_ >= x ==> kept(reading_) <= limit_)
    {
        assume same : reading_ == x;
        assume below : limit_ >= x;
        let h = within(x);
        exact h;
    }

    unsigned reading() const {
        return reading_;
    }
};

int main() {
    Meter meter(1u, 2u);
    return meter.reading() == 1u ? 0 : 1;
}
