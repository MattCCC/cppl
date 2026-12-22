// SPEC: REFINE-015, CXXTYPE-006, CXXTYPE-015, CXXTYPE-016, FORALL-001.
type Below(unsigned limit) = unsigned where (self < limit);
type Between(unsigned lo, unsigned hi) = unsigned where (lo <= self && self < hi);
type Above(unsigned limit) = unsigned where (self > limit);
struct Item {
    unsigned value;
};
type Within(unsigned n) = Item where (self.value < n);
namespace higher {
type Within(unsigned n) = Item where (self.value > n);
}

law at_bound(@Seq<Below<7u>> s, @N i)
    expects (i < size(s))
    proves (at(s, i) < 7u);
law set_key(@Set<Below<7u>> s)
    proves (contains(s, 3u) == contains(s, 3u));
law map_value(@Map<Below<5u>, Above<8u>> m)
    expects (contains(m, 1u))
    proves (at(m, 1u) > 8u);
law nested(@Map<@N, @Seq<Below<6u>>> m)
    expects (contains(m, 0) && size(at(m, 0)) > 0)
    proves (at(at(m, 0), 0) < 6u);
law quantified()
    proves (forall (@Seq<Below<10u>> s) { size(s) > 0 ==> at(s, 0) < 10u });
law repeated(@Map<Below<5u>, Below<10u>> m)
    expects (contains(m, 1u))
    proves (at(m, 1u) < 10u);
law records(@Seq<Within<4u>> s, @N i)
    expects (i < size(s))
    proves (at(s, i).value < 4u);
law same(@Seq<Below<8u>> s)
    proves (Eq<@Seq<Below<8u>>>(s, s));
law nested_repeated(@Map<Below<5u>, @Seq<Below<10u>>> m)
    expects (contains(m, 1u) && size(at(m, 1u)) > 0)
    proves (at(at(m, 1u), 0) < 10u);
law copy(@Seq<Below<10u>> s)
    proves (exists (@Seq<Below<10u>> t) { Eq<@Seq<Below<10u>>>(s, t) });
law agree(@Seq<Below<7u>> s, @Seq<Below<7u>> t, @N i)
    expects (Eq<@Seq<Below<7u>>>(s, t) && i < size(s))
    proves (at(s, i) == at(t, i));
law qualified(@Map<Within<5u>, higher::Within<8u>> m, Within<5u> i)
    expects (contains(m, i))
    proves (at(m, i).value > 8u);
law nested_key(@Map<@Seq<Below<8u>>, unsigned> m, @Seq<Below<8u>> s)
    proves (contains(m, s) == contains(m, s));

// SPEC: DEP-006, DEP-007. The map key and the sequence index are
// additional logical binders. Neither can capture n.
law indexed(unsigned n, @Map<unsigned, @Seq<Below<n>>> m)
    expects (contains(m, 0u) && size(at(m, 0u)) > 0)
    proves (at(at(m, 0u), 0) < n);
law two_bounds(unsigned k, unsigned n, @Map<Below<k>, Between<2u, n>> m, unsigned i)
    expects (i < k && contains(m, i))
    proves (2u <= at(m, i) && at(m, i) < n);
law symbolic_set(unsigned n, @Set<Below<n>> s, unsigned i)
    expects (i < n)
    proves (contains(s, i) == contains(s, i));
law bound_record(unsigned short n, @Seq<Within<n>> s, @N i)
    expects (i < size(s))
    proves (at(s, i).value < n);
law bound_sequence()
    proves (forall (unsigned n, @Seq<Below<n>> s, @N i) { i < size(s) ==> at(s, i) < n });
law bound_copy(unsigned n, @Seq<Below<n>> s)
    proves (exists (@Seq<Below<n>> t) { Eq<@Seq<Below<n>>>(s, t) });
law bound_same(unsigned n, @Seq<Below<n>> s)
    proves (Eq<@Seq<Below<n>>>(s, s));
constexpr unsigned limit(unsigned n) {
    return n + 2;
}
law computed_bound(@Seq<Below<limit(3u)>> s, @N i)
    expects (i < size(s))
    proves (at(s, i) < 5u);

// SPEC: DEP-006. The index domain is required before any lookup.
type Small = unsigned where (self <= 10u);
type Capped(Small n) = unsigned where (self <= n);
law nested_domain(Small n, @Map<unsigned, @Seq<Capped<n>>> m)
    expects (contains(m, 0u) && size(at(m, 0u)) > 0)
    proves (at(at(m, 0u), 0) <= n);
law quantified_domain()
    proves (forall (Small n, @Seq<Capped<n>> s) { size(s) == size(s) });
law domain_witness(Small n, @Seq<Capped<n>> s)
    proves (exists (@Seq<Capped<n>> t) { Eq<@Seq<Capped<n>>>(s, t) });

proof identity(@Seq<Below<8u>> s)
    proves (Eq<@N>(size(s), size(s)))
{
    refl;
}
proof reuse(@Seq<Below<8u>> s)
    proves (Eq<@N>(size(s), size(s)))
{
    exact identity(s);
}

proof bound_identity(unsigned n, @Seq<Below<n>> s)
    proves (Eq<@N>(size(s), size(s)))
{
    refl;
}
proof bound_reuse(unsigned other, unsigned n, @Seq<Below<n>> s)
    proves (Eq<@N>(size(s), size(s)))
{
    exact bound_identity(n, s);
}

// SPEC: DEP-006. Each conversion on the path from the previous binder
// preserves its value. This includes promotions beneath a unary plus.
law widened_bound(unsigned short n, @Seq<Below<static_cast<unsigned>(n)>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < n);
// SPEC: DEP-009, ARITH-008. Preserve the explicitly converted value,
// including truncation when the source binder exceeds the target range.
type SameByte(unsigned char n) = unsigned where (self == n);
law low_byte(unsigned n, @Seq<SameByte<static_cast<unsigned char>(n)>> s)
    expects (size(s) > 0)
    proves (at(s, 0) == static_cast<unsigned char>(n));
law promoted_bound(unsigned n, @Map<unsigned, Below<+n>> m)
    expects (contains(m, 1u))
    proves (at(m, 1u) < n);
law braced_bound(unsigned short n, @Seq<Below<unsigned{n}>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < n);

// SPEC: DEP-006, DEP-007, ARITH-006, ARITH-007, ARITH-010. Computed
// bounds keep C++ arithmetic, including wrapping and selected branches.
law add_bound(unsigned n, @Seq<Below<n + 1u>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < n + 1u);
law nested_product(unsigned a, unsigned b, @Map<unsigned, @Seq<Below<a * b>>> m)
    expects (contains(m, 0u) && size(at(m, 0u)) > 0)
    proves (at(at(m, 0u), 0) < a * b);
law guarded_division(unsigned n, @Seq<Below<n == 0u ? 3u : 7u / n>> s)
    proves (size(s) == size(s));
// SPEC: DEP-009, ARITH-005, EXPR-010. The count has its own promoted
// type. Parentheses distinguish the operator from the closing brackets.
law doubled_bound(unsigned n, @Seq<Below<(n << 1)>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < (n << 1));
law halved_bound(unsigned n, @Map<unsigned, Below<(n >> 1u)>> m)
    expects (contains(m, 0u))
    proves (at(m, 0u) < (n >> 1u));
law quantified_shift(unsigned n)
    proves (forall (@Seq<Below<(n >> 2)>> s) { size(s) > 0 ==> at(s, 0) < (n >> 2) });
law computed_eq(unsigned n, @Seq<Below<n + 3u>> s)
    proves (Eq<@Seq<Below<n + 3u>>>(s, s));
law computed_quantifier(unsigned a)
    proves (forall (unsigned n, @Seq<Below<n + a>> s) { size(s) > 0 ==> at(s, 0) < n + a });

// SPEC: DEP-009, CONTRACT-009, CONTRACT-019, INDUCT-005. A collection
// index moves with its binder, including through a nested lookup.
verified void separate()
    ensures (forall (unsigned n, unsigned k, @Seq<Below<k>> s) { size(s) > 0 ==> at(s, 0) < k })
{}
verified unsigned snapshot(unsigned& x)
    ensures (result == old(x) && (forall (unsigned n, unsigned k, @Seq<Below<k>> s) { size(s) > 0 ==> at(s, 0) < k }))
{
    return x;
}
verified unsigned invariant_scope(unsigned x)
    invariant (forall (unsigned n, unsigned k, @Seq<Below<k>> s) { size(s) > 0 ==> at(s, 0) < k })
    ensures (result == x)
{
    return x;
}
verified void nested_scope()
    ensures (forall (unsigned n, unsigned k, @Map<unsigned, @Seq<Below<k + 1u>>> m) {
        contains(m, 0u) && size(at(m, 0u)) > 0 ==> at(at(m, 0u), 0) < k + 1u
    })
{}
law indexed_fact(unsigned n)
    proves (forall (@Seq<Below<n>> s) { size(s) > 0 ==> at(s, 0) < n });
proof shifted_bound(unsigned n, unsigned k)
    proves (Eq<unsigned>(n, n))
{
    induction n {
        zero => {
            let h : forall (@Seq<Below<k>> s) { size(s) > 0 ==> at(s, 0) < k } = indexed_fact(k);
            refl;
        }

        successor(pred) => {
            let h : forall (@Seq<Below<pred>> s) { size(s) > 0 ==> at(s, 0) < pred } = indexed_fact(pred);
            refl;
        }
    }
}
type SignedBelow(int bound) = int where (self < bound);
type Modest = int where (self >= 0 && self < 100);
law defined_sum(Modest n, @Seq<SignedBelow<n + 1>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < n + 1);
proof expression_identity(unsigned n, @Seq<Below<n + 1u>> s)
    proves (Eq<@N>(size(s), size(s)))
{
    refl;
}
proof expression_reuse(unsigned a, unsigned b, @Seq<Below<a + b + 1u>> s)
    proves (Eq<@N>(size(s), size(s)))
{
    exact expression_identity(a + b, s);
}

// SPEC: PROP-001, CXXTYPE-009, CXXTYPE-010. A relation between a
// runtime object and a mathematical sequence is a proof premise. The
// record's length alone supplies no facts about an unrelated sequence.
struct Header {
    unsigned length;
};
law modeled_header(Header header, @Seq<unsigned> values)
    expects (@N(header.length) == size(values) && size(values) > 0)
    proves (header.length > 0u);
law modeled_read(Header header, @Seq<unsigned> values, @N i)
    expects (@N(header.length) == size(values) && i < @N(header.length))
    proves (at(values, i) == at(values, i));

int main() {
    return 0;
}
