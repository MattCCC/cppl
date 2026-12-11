// SPEC: CLASS-005, CLASS-015, DEFINEDBEHAVIOR-026
// A destructor is declared not to throw, so one that may throw ends the program
// through std::terminate. A destructor that is not verified runs code whose
// effects are not modeled, so a local of its class is refused.
struct Unverified {
    unsigned count;

    ~Unverified() {}
};

verified unsigned unverified_local(unsigned value)
    ensures (result == value)
{
    Unverified local{value};
    return local.count;
}

unsigned plain(unsigned value) {
    return value;
}

struct Calls {
    unsigned count;

    verified ~Calls()
        ensures (true)
    {
        const unsigned copied = plain(count);
        static_cast<void>(copied);
    }
};

struct Throws {
    unsigned count;

    verified ~Throws()
        ensures (true)
    {
        if (count != 0u) {
            throw 1;
        }
    }
};

int main() {
    return static_cast<int>(unverified_local(0u));
}
