// SPEC: STDOBL-024, STDOBL-025, STDOBL-026, STORAGE-010
#include <memory>
#include <utility>

verified unsigned moved_from(unsigned x)
    ensures (result == x)
{
    auto p = std::make_unique<unsigned>(x);
    auto q = std::move(p);
    return *p;
}

verified int after_reset()
    ensures (result == 7)
{
    auto p = std::make_shared<int>(7);
    p.reset();
    return *p;
}

verified int after_expiry()
    ensures (result == 7)
{
    auto p = std::make_shared<int>(7);
    std::weak_ptr<int> w = p;
    p.reset();
    auto q = w.lock();
    return *q;
}

verified int after_release()
    ensures (result == 7)
{
    auto p = std::make_unique<int>(7);
    p.release();
    return *p;
}

// SPEC: MEM-005, STDOBL-025
using Shared = std::shared_ptr<unsigned>;

verified unsigned cast_consumed(unsigned x)
    ensures (result == x)
{
    Shared source = std::make_shared<unsigned>(x);
    Shared target = static_cast<Shared&&>(source);
    return *source;
}

verified int stale_owner()
    ensures (result == 7)
{
    auto p = std::make_shared<int>(7);
    auto q = p;
    *q = 8;
    return *p;
}
