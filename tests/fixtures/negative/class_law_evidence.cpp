pure unsigned kept(unsigned x) {
    return x;
}

class Meter {
    unsigned reading_;

  public:
    explicit Meter(unsigned reading) : reading_(reading) {}

    law single(unsigned x)
        expects (reading_ == x)
        proves (kept(reading_) == x);

    // The law speaks of this object's reading, never of another value.
    proof other_value(unsigned r, unsigned x)
        proves (r == x ==> kept(r) == x)
    {
        exact single(x);
    }

    // The object is supplied, so a written argument for it is one too many.
    proof object_written(unsigned x)
        proves (reading_ == x ==> kept(reading_) == x)
    {
        exact single(reading_, x);
    }
};

int main() {
    return 0;
}
