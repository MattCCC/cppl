// SPEC: CONSTRUCT-149
// RFC 0022: the refused twin of subset/x149_downcast.cpp (downcast), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

struct Base {
    unsigned tag;
};
struct Derived : Base {
    unsigned extra;
};

verified unsigned probe(Derived derived)
    ensures (result == derived.tag)
{
    return static_cast<const Derived&>(static_cast<const Base&>(derived)).extra;
}

int main() {
    const Derived derived{{2u}, 3u};
    return probe(derived) == 3u ? 0 : 1;
}
