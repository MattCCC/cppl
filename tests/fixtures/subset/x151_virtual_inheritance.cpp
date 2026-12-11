// SPEC: CONSTRUCT-151, COVERAGE-054
// RFC 0022, the V1 verified subset: a verified body may use this construct, virtual inheritance,
// and it is modeled. Its refused twin is negative/subset/x151_virtual_inheritance.cpp.

struct Root {
    unsigned root;
};
struct Middle : virtual Root {
    unsigned middle;

    verified unsigned get_root() const
        ensures (result == root)
    {
        return root;
    }
};

int main() {
    Middle middle{};
    middle.root = 2u;
    return middle.get_root() == 2u ? 0 : 1;
}
