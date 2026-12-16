// SPEC: REFINE-008, REFINE-015, TEMPLATE-001, DEP-006
// The default of an alias template must be evaluated using the resolved
// declaration and the bound earlier parameter, not another same-spelled name.
type Index(unsigned n) = unsigned where (self < n);
struct Limit {
    static constexpr unsigned above(unsigned n) {
        return n + 1u;
    }
};
namespace other {
struct Limit {
    static constexpr unsigned above(unsigned n) {
        return n + 5u;
    }
};
} // namespace other
template <unsigned N, unsigned Bound = Limit::above(N)> using Local = Index<Bound>;
template <unsigned N, unsigned Bound = other::Limit::above(N)> using Remote = Index<Bound>;

verified unsigned local_limit(Local<3u> n)
    ensures (result < 4u)
{
    return n;
}
verified unsigned remote_limit(Remote<3u> n)
    ensures (result < 8u)
{
    return n;
}

// The initializer mentions the same alias, but the member's type has bound 4.
template <unsigned N> using Slot = Index<N>;
struct Box {
    Slot<4u> value = Slot<8u>{3u};
};
verified unsigned initialized_member()
    ensures (result < 4u)
{
    Box box{};
    return box.value;
}

int main() {
    return local_limit(3u) == 3u && remote_limit(7u) == 7u && initialized_member() == 3u ? 0 : 1;
}
