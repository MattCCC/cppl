// SPEC: CLASS-005, CONTRACT-005
// A destructor's contract is stated where its class declares it: a definition
// outside the class inherits it, and may not mark itself verified.
struct Qualified {
    unsigned count;

    ~Qualified();
};

verified Qualified::~Qualified() {}

int main() {
    return 0;
}
