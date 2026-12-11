// SPEC: CONSTRUCT-148, COVERAGE-053
// RFC 0022, the V1 verified subset: a verified body may use this construct, base class conversion,
// and it is modeled. Its refused twin is negative/subset/x148_base_class_conversion.cpp.

struct Base {
    unsigned tag;
};
struct Derived : Base {
    unsigned extra;
};

verified unsigned tag_of(const Base& base)
    ensures (result == base.tag)
{
    return base.tag;
}

verified unsigned probe(const Derived& derived)
    ensures (result == derived.tag)
{
    return tag_of(derived);
}

int main() {
    const Derived derived{{2u}, 3u};
    return probe(derived) == 2u ? 0 : 1;
}
