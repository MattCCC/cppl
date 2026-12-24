// SPEC: CONSTRUCT-065
struct Base {
    unsigned tag;
};
struct Derived : Base {
    unsigned extra;
};

verified unsigned probe(const Derived& item)
    ensures (result == item.tag)
{
    return dynamic_cast<const Base&>(item).tag;
}

int main() {
    return probe(Derived{{2u}, 3u}) == 2u ? 0 : 1;
}
