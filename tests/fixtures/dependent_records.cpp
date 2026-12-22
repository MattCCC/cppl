// SPEC: REFINE-015, DEP-002, DEP-006, DEP-007, SCOPE-001, ERASE-003.
struct Item {
    unsigned value;
};
struct Range {
    unsigned bound;
};
type Within(unsigned n) = Item where (self.value < n);
template <unsigned N> using Next = Within<N + 1u>;
type Index(unsigned n) = unsigned where (self < n);

law literal(Within<4u> x)
    proves (x.value < 4u);
law bounded()
    proves (forall (Within<5u> x) { x.value < 5u });
law projected(unsigned n)
    proves (forall (Within<n> x) { x.value < n });
law shadow(unsigned n)
    expects (n == 3u)
    proves (forall (Index<n> n) { n < 3u });
law nested_shadow()
    proves (forall (unsigned n) { n == 3u ==> exists (Index<n> n) { n == 1u } });
law preserve(Item x)
    expects (x.value < 4u)
    proves (exists (Within<4u> i) { i.value == x.value });

verified unsigned forwarded(Next<4u> x)
    ensures (result < 5u && result == x.value)
{
    return x.value;
}

verified auto carry(const unsigned n, const Within<n> item) -> Within<n>
    ensures (result.value == item.value)
{
    return item;
}

verified unsigned read(const Range r, const Index<r.bound> i)
    ensures (result < r.bound && result == i)
{
    return i;
}

verified unsigned use()
    ensures (result == 3u)
{
    Item i{3u};
    Item j = carry(4u, i);
    Range r{4u};
    return read(r, forwarded(j));
}

int main() {
    return use() != 3u;
}
