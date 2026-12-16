// SPEC: TEMPLATE-001, CLASS-015
// The contract of a member of a class template is checked at each
// specialization the unit instantiates, against the object's own members, so a
// false claim about one is refused where the program uses the member.
template <typename T> struct Box {
    unsigned value;

    verified unsigned get() const
        ensures (result == value + 1u)
    {
        return value;
    }
};

int main() {
    const Box<int> box{1u};
    return static_cast<int>(box.get());
}
