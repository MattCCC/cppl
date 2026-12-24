// SPEC: CONSTRUCT-074
#include <typeinfo>

struct Base {
    virtual ~Base() = default;
};
struct Derived final : Base {
    unsigned value;
};

verified bool probe(Derived item)
    ensures (result == true)
{
    return typeid(static_cast<const Base&>(item)) == typeid(item);
}

int main() {
    return probe(Derived{}) == true ? 0 : 1;
}
