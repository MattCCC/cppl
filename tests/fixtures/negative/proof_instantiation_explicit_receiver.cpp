// SPEC: ERASE-019
// A contract on an explicit object parameter inspects a class with a member
// template that the executing program does not instantiate.
struct Tally {
    unsigned count;

    verified bool holds(auto expected) const
        ensures (result == (count == expected))
    {
        return count == expected;
    }

    verified void put(this auto& self, unsigned value)
        ensures (self.count == value)
    {
        self.count = value;
    }
};

int main() {
    Tally tally{0u};
    tally.put(1u);
    return 0;
}
