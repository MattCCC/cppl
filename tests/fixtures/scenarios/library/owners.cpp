// A `std::unique_ptr` owns one object or none. Moved from it is null, `release`
// gives the object up, `reset` destroys it, and reading a null one is undefined.
//
// SPEC: STDOBL-024, STORAGE-008, DEFINEDBEHAVIOR-008, DEFINEDBEHAVIOR-014
#include <memory>
#include <utility>

namespace owners {

verified unsigned true_reads_what_it_owns(unsigned n)
    ensures (result == n)
{
    const std::unique_ptr<unsigned> p = std::make_unique<unsigned>(n);
    return *p;
}

verified unsigned false_reads_a_null_one()
    ensures (result == result)
{
    const std::unique_ptr<unsigned> p;
    return *p;
}

verified unsigned false_reads_without_asking(std::unique_ptr<unsigned> p)
    ensures (result == result)
{
    return *p;
}

verified unsigned true_asks_first(std::unique_ptr<unsigned> p)
    expects (readable(p))
    ensures (result == result)
{
    if (p) {
        return *p;
    }
    return 0u;
}

verified unsigned true_move_hands_it_over(unsigned n)
    ensures (result == n)
{
    std::unique_ptr<unsigned> p = std::make_unique<unsigned>(n);
    const std::unique_ptr<unsigned> q = std::move(p);
    return *q;
}

verified unsigned false_reads_what_it_gave_away(unsigned n)
    ensures (result == n)
{
    std::unique_ptr<unsigned> p = std::make_unique<unsigned>(n);
    const std::unique_ptr<unsigned> q = std::move(p);
    return *p;
}

verified bool true_moved_from_is_null(unsigned n)
    ensures (result)
{
    std::unique_ptr<unsigned> p = std::make_unique<unsigned>(n);
    const std::unique_ptr<unsigned> q = std::move(p);
    return p == nullptr;
}

verified bool true_reset_leaves_null(unsigned n)
    ensures (result)
{
    std::unique_ptr<unsigned> p = std::make_unique<unsigned>(n);
    p.reset();
    return p == nullptr;
}

verified unsigned false_reads_after_reset(unsigned n)
    ensures (result == n)
{
    std::unique_ptr<unsigned> p = std::make_unique<unsigned>(n);
    p.reset();
    return *p;
}

verified unsigned true_writes_through(unsigned n)
    ensures (result == 5u)
{
    const std::unique_ptr<unsigned> p = std::make_unique<unsigned>(n);
    *p = 5u;
    return *p;
}

// Two owners own two objects.
verified unsigned true_two_owners_are_apart(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    const std::unique_ptr<unsigned> p = std::make_unique<unsigned>(n);
    const std::unique_ptr<unsigned> q = std::make_unique<unsigned>(n);
    *q = n + 1u;
    return *p;
}

verified unsigned false_two_owners_share(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    const std::unique_ptr<unsigned> p = std::make_unique<unsigned>(n);
    const std::unique_ptr<unsigned> q = std::make_unique<unsigned>(n);
    *q = n + 1u;
    return *p;
}

} // namespace owners
