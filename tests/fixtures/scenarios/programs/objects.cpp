// Objects, references, closures and library types: what is proven of each is
// what the running program finds.
//
// SPEC: STORAGE-007, STORAGE-008, CONSTRUCT-078, STDMODEL-003, STDMODEL-004, STDMODEL-011
#include <array>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace {

struct Point {
    int x;
    int y;
};

class Account {
  public:
    verified explicit Account(unsigned start)
        ensures (balance_ == start)
        : balance_(start)
    {}
    verified void deposit(unsigned amount)
        expects (balance_ <= 1000u && amount <= 1000u)
        ensures (balance_ == old(balance_) + amount)
    {
        balance_ += amount;
    }
    verified bool withdraw(unsigned amount)
        ensures (result == (old(balance_) >= amount))
        ensures (balance_ == (result ? old(balance_) - amount : old(balance_)))
    {
        if (balance_ < amount) {
            return false;
        }
        balance_ -= amount;
        return true;
    }
    verified unsigned balance() const
        ensures (result == balance_)
    {
        return balance_;
    }

  private:
    unsigned balance_;
};

verified Point true_turned(Point p)
    expects (p.x > -1000 && p.x < 1000)
    ensures (result.x == p.y && result.y == -p.x)
{
    return Point{p.y, -p.x};
}

verified void true_moved(Point& p, int by)
    expects (p.x > -1000 && p.x < 1000 && by > -1000 && by < 1000)
    ensures (p.x == old(p.x) + by && p.y == old(p.y))
{
    p.x += by;
}

verified unsigned true_account_history()
    ensures (result == 25u)
{
    Account account(10u);
    account.deposit(20u);
    account.withdraw(100u);
    account.withdraw(5u);
    return account.balance();
}

verified unsigned true_closure_state()
    ensures (result == 23u)
{
    unsigned calls = 0u;
    auto count = [&calls, step = 2u]() mutable {
        ++calls;
        step += 1u;
        return step;
    };
    count();
    const unsigned second = count();
    return calls * 10u + second - 1u;
}

verified unsigned true_optional_or(std::optional<unsigned> held)
    ensures (result == (held.has_value() ? *held : 7u))
{
    return held.value_or(7u);
}

verified unsigned true_variant_index(std::variant<unsigned, int> held)
    ensures (held.index() > 1u || result == held.index())
{
    return static_cast<unsigned>(held.index());
}

verified unsigned true_array_sum(const std::array<unsigned, 3>& a)
    expects (a[0] < 100u && a[1] < 100u && a[2] < 100u)
    ensures (result == a[0] + a[1] + a[2])
{
    return a[0] + a[1] + a[2];
}

verified std::size_t true_vector_length(std::size_t n)
    expects (n <= 100u)
    ensures (result == n)
{
    std::vector<unsigned> v;
    std::size_t i = 0u;
    while (i < n)
        invariant (i <= n && v.size() == i)
    {
        v.push_back(1u);
        ++i;
    }
    return v.size();
}

verified int true_bindings(Point p)
    expects (p.x > -1000 && p.x < 1000 && p.y > -1000 && p.y < 1000)
    ensures (result == p.x - p.y)
{
    const auto [x, y] = p;
    return x - y;
}

} // namespace

int main() {
    const Point turned = true_turned(Point{3, 4});
    Point moved{1, 2};
    true_moved(moved, 5);
    const bool ok = turned.x == 4 && turned.y == -3 && moved.x == 6 && moved.y == 2 && true_account_history() == 25u &&
                    true_closure_state() == 23u && true_optional_or(std::nullopt) == 7u && true_optional_or(3u) == 3u &&
                    true_variant_index(-1) == 1u && true_variant_index(1u) == 0u &&
                    true_array_sum({1u, 2u, 3u}) == 6u && true_vector_length(17u) == 17u &&
                    true_bindings(Point{5, 7}) == -2;
    return ok ? 0 : 1;
}
