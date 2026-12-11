// SPEC: CONSTRUCT-148, COVERAGE-053
// RFC 0022: the refused twin of subset/x148_base_class_conversion.cpp (base class conversion), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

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
    ensures (result == derived.extra)
{
    return tag_of(derived);
}

int main() {
    const Derived derived{{2u}, 3u};
    return probe(derived) == 2u ? 0 : 1;
}
