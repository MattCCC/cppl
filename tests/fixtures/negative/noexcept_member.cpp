// SPEC: CLASS-004, EXCEPT-002, EXCEPTCONCUR-005, EXCEPTCONCUR-006.
// The call that may throw is implicit. Scanning the written constructor
// body and its explicit initializers cannot establish exception freedom.

struct Member {
    unsigned stored;

    verified explicit Member(unsigned value = 1u)
        ensures (stored == value) : stored(value) {
        if (value != 0u) {
            throw value;
        }
    }
};

struct Owner {
    Member member;
    unsigned count;

    verified explicit Owner(unsigned value) noexcept(true)
        ensures (count == value) : count(value) {}
};

int main() {
    Owner owner(0u);
    return static_cast<int>(owner.count);
}
