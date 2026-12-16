// SPEC: CLASS-021, TERMINATION-005, TERMINATION-007
// A tie on the first component still requires the last to be no larger.
namespace {
struct Ranked {
    virtual ~Ranked() = default;
    virtual verified unsigned down(unsigned n, unsigned k) const
        expects (k <= n)
        ensures (result == 0u)
        decreases (@N(n), k) = 0;
};

struct Larger final : Ranked {
    verified unsigned down(unsigned n, unsigned k) const override
        expects (k <= n)
        ensures (result == 0u)
        decreases (n, @N(n))
    {
        return 0u;
    }
};
} // namespace

int main() {
    Larger l;
    return static_cast<int>(l.down(2u, 1u));
}
