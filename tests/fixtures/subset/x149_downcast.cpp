// SPEC: CONSTRUCT-149
// RFC 0022, the V1 verified subset: a verified body may use this construct, downcast,
// and it is modeled. Its refused twin is negative/subset/x149_downcast.cpp.

struct Base {
    unsigned tag;
};
struct Derived : Base {
    unsigned extra;
};

verified unsigned probe(Derived derived)
    ensures (result == derived.extra)
{
    return static_cast<const Derived&>(static_cast<const Base&>(derived)).extra;
}

int main() {
    const Derived derived{{2u}, 3u};
    return probe(derived) == 3u ? 0 : 1;
}
