// SPEC: STDOBL-024, STDOBL-025, STDOBL-026, STORAGE-010, ERASE-003
#include <memory>
#include <utility>

using Shared = std::shared_ptr<unsigned>;

verified unsigned moved(unsigned x)
    ensures (result == x)
{
    auto p = std::make_unique<unsigned>(x);
    auto q = std::move(p);
    if (p.get() != nullptr)
        return 0u;
    return *q;
}

verified unsigned shared_write(unsigned x)
    ensures (result == x)
{
    Shared p = std::make_shared<unsigned>(0u);
    Shared q = p;
    *q = x;
    return *p;
}

verified bool observed()
    ensures (result)
{
    auto p = std::make_shared<int>(7);
    std::weak_ptr<int> w = p;
    auto q = w.lock();
    bool two = w.use_count() == 2;
    p.reset();
    bool one = q.use_count() == 1 && !w.expired() && *q == 7;
    q.reset();
    auto empty = w.lock();
    return two && one && w.expired() && empty.get() == nullptr;
}

verified unsigned swapped(unsigned x)
    ensures (result == x)
{
    std::unique_ptr<unsigned> a = std::make_unique<unsigned>(x);
    std::unique_ptr<unsigned> b;
    a.swap(b);
    return *b;
}

verified bool reassigned()
    ensures (result)
{
    auto a = std::make_unique<int>(7);
    std::shared_ptr<int> b = std::move(a);
    std::weak_ptr<int> w = b;
    std::shared_ptr<int> c;
    c = b;
    b.reset();
    std::shared_ptr<int> d(w);
    *c = 9;
    return a.get() == nullptr && w.use_count() == 2 && *d == 9;
}

int main() {
    return moved(21) == 21 && shared_write(23) == 23 && observed() && swapped(19) == 19 && reassigned() ? 0 : 1;
}
