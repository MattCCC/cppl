// SPEC: CONSTRUCT-151, COVERAGE-054
// RFC 0022: the refused twin of subset/x151_virtual_inheritance.cpp (virtual inheritance), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

struct Root {
    unsigned root;
};
struct Middle : virtual Root {
    unsigned middle;

    verified unsigned get_root() const
        ensures (result == middle)
    {
        return root;
    }
};

int main() {
    Middle middle{};
    middle.root = 2u;
    return middle.get_root() == 2u ? 0 : 1;
}
