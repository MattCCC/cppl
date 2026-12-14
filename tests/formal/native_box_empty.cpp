// Exercise the exact production header, including the live moved-from state.
#include "cppl/kernel/box.hpp"

#include <cassert>
#include <memory>
#include <utility>

namespace k = cppl::kernel;
namespace {
struct Payload {
    int n;
    // Arrow must not use a payload-defined overloaded address operator.
    const Payload* operator&() const {
        return nullptr;
    }
    friend bool operator==(const Payload&, const Payload&) = default;
};
template <class F> void refuses(F&& f) {
    bool caught = false;
    try {
        std::forward<F>(f)();
    } catch (const k::InvalidBoxAccess&) {
        caught = true;
    }
    assert(caught);
}
} // namespace
int main() {
    k::Box<Payload> a{Payload{42}};
    const auto* address = a.get_if();
    assert(address && a.operator->() == address && std::addressof(a.get()) == address);
    k::Box<Payload> b{std::move(a)};
    assert(!a.get_if() && b.get_if() == address);
    refuses([&] { (void)*a; });
    refuses([&] { (void)a.get(); });
    refuses([&] { (void)a->n; });
    refuses([&] {
        k::Box<Payload> copy{a};
        (void)copy;
    });
    refuses([&] { b = a; });
    assert(b.get_if() == address && b->n == 42 && !a.get_if());
    refuses([&] { (void)(a == b); });
    refuses([&] { (void)(b == a); });
    refuses([&] { (void)(a == a); });
    const auto& alias = a;
    a = alias; // self-assignment of a live empty owner is a no-op
    assert(!a.get_if());
    k::Box<Payload> c{std::move(a)}; // empty ownership may be transferred
    assert(!a.get_if() && !c.get_if());
    a = b; // restore a live value by deep copy
    assert(a == b && a.get_if() != b.get_if());
    c = std::move(b);
    assert(!b.get_if() && c.get_if() == address && c->n == 42);
    a = std::move(b); // a live value can be replaced by an empty moved owner
    assert(!a.get_if() && !b.get_if());
    refuses([&] { (void)*a; });
    assert(c->n == 42);
}
