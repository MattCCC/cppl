// SPEC: STDOBL-024, VERIFIED-048, STDMODEL-018, DEFINEDBEHAVIOR-008
#include <memory>

using Owner = std::unique_ptr<unsigned>;

verified unsigned guarded(Owner p)
    expects (readable(p))
    ensures (result == result)
{
    if (p) {
        return *p;
    }
    return 7u;
}

verified bool repeated(const Owner p)
    expects (readable(p))
    ensures (result)
{
    if (!p) {
        return true;
    }
    return *p == *p;
}

verified unsigned paired(Owner a, Owner b)
    expects (readable(a) && readable(b))
    ensures (result == result)
{
    if (a && b) {
        return *a + *b;
    }
    return 0u;
}

verified unsigned fallback(Owner p, unsigned n)
    expects (n < 10u && (readable(p) && n > 0u))
    ensures (result == result)
{
    if (p) {
        return *p;
    }
    return n;
}

verified void observe(Owner p)
    expects (readable(p))
    ensures (true)
{
    if (p) {
        return;
    }
}

int main() {
    observe({});
    observe(std::make_unique<unsigned>(7u));
    return guarded({}) != 7u || guarded(std::make_unique<unsigned>(19u)) != 19u ||
           !repeated({}) || !repeated(std::make_unique<unsigned>(73u)) ||
           fallback({}, 6u) != 6u || fallback(std::make_unique<unsigned>(9u), 5u) != 9u ||
           paired({}, std::make_unique<unsigned>(11u)) != 0u ||
           paired(std::make_unique<unsigned>(4u), std::make_unique<unsigned>(8u)) != 12u;
}
