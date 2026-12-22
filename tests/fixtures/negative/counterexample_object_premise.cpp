// A premise about every object of a class is decided by the members it reads
// (SPEC.md CEX-001): this one leaves `bound` any value from ten up.
struct Limits {
    unsigned int low;
    unsigned int high;
};

law every_low_is_below(unsigned int bound)
    expects (forall (Limits l) { l.low < 10u ==> l.low < bound })
    proves (bound > 20u);

int main() {
    return 0;
}
