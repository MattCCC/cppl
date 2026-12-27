// SPEC: STDOBL-024, VERIFIED-048, DEFINEDBEHAVIOR-008, VERIFIED-043
#include <memory>
#include <utility>

namespace owners {
// The original guard alone does not establish initialization.
verified unsigned true_asks_first(std::unique_ptr<unsigned> p)
    ensures (result == result)
{
    if (p) {
        return *p;
    }
    return 0u;
}
} // namespace owners

using Owner = std::unique_ptr<unsigned>;

verified unsigned missing_test(Owner p)
    expects (readable(p))
    ensures (result == result)
{
    return *p;
}

verified unsigned wrong_arm(Owner p)
    expects (readable(p))
    ensures (result == result)
{
    if (p) {
        return 0u;
    }
    return *p;
}

verified unsigned different(Owner a, Owner b)
    expects (readable(a) && readable(b))
    ensures (result == result)
{
    if (a) {
        return *b;
    }
    return 0u;
}

verified unsigned wrong_grant(Owner a, Owner b)
    expects (readable(a))
    ensures (result == result)
{
    if (b) {
        return *b;
    }
    return 0u;
}

verified unsigned invented_value(Owner p)
    expects (readable(p))
    ensures (result == 0u)
{
    if (p) {
        return *p;
    }
    return 0u;
}

verified unsigned after_reset(Owner p)
    expects (readable(p))
    ensures (result == result)
{
    if (p) {
        p.reset();
        return *p;
    }
    return 0u;
}

verified unsigned clobber(Owner p)
    expects (readable(p))
    ensures (result == 5u)
{
    if (p) {
        *p = 5u;
        return *p;
    }
    return 5u;
}

verified unsigned read_after_transfer(Owner p)
    expects (readable(p))
    ensures (result == result)
{
    if (p) {
        Owner q = std::move(p);
        return *p;
    }
    return 0u;
}

verified unsigned requires_initialization(Owner p)
    expects (readable(p))
    ensures (result == result)
{
    if (p) {
        return *p;
    }
    return 0u;
}

verified unsigned unchecked_transfer()
    ensures (result == result)
{
    return requires_initialization(Owner(new unsigned));
}

verified void write_access(Owner p)
    expects (writable(p))
    ensures (true)
{}

verified void counted(Owner p)
    expects (readable(p, 1u))
    ensures (true)
{}

verified void test_in_clause(Owner p)
    expects (p == nullptr || readable(p))
    ensures (true)
{}
