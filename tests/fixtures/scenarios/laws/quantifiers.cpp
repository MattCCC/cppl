// The order of quantifiers, what a premise may be used at, and an empty range:
// `forall` over nothing holds and `exists` over nothing does not.
//
// SPEC: FORALL-001, FORALL-002, EXISTS-001, EXISTS-002, PROP-001

namespace quantifiers {

law true_for_each_some(unsigned bound)
    expects (bound > 0u)
    proves (forall (unsigned x) { x < bound ==> (exists (unsigned y) { y < bound && y <= x }) });

// One number that is below every other one, itself included.
law false_some_for_all_strictly(unsigned bound)
    expects (bound > 0u)
    proves (exists (unsigned y) { forall (unsigned x) { y < x } });

law true_some_for_all()
    proves (exists (unsigned y) { forall (unsigned x) { y <= x } });

law false_order_of_quantifiers_exchanged()
    proves (exists (@Z y) { forall (@Z x) { y > x } });

law true_empty_range_holds()
    proves (forall (unsigned x) { x < 0u ==> x == 77u });

law false_empty_range_has_a_member()
    proves (exists (unsigned x) { x < 0u && x == x });

law true_used_at_one_value(unsigned n)
    expects (forall (unsigned x) { x < 10u ==> x < n })
    proves (n >= 10u);

law false_used_outside_its_range(unsigned n)
    expects (forall (unsigned x) { x < 10u ==> x < n })
    proves (n >= 11u);

law true_contradicting_instances(unsigned n)
    expects (forall (unsigned x) { x == n })
    proves (1u == 2u);

law true_negation_of_forall(unsigned bound)
    expects (!(forall (unsigned x) { x < bound }))
    proves (exists (unsigned x) { x >= bound });

law false_negation_of_forall_is_forall(unsigned bound)
    expects (!(forall (unsigned x) { x < bound }))
    proves (forall (unsigned x) { x >= bound });

law true_witness_of_a_witness(unsigned n)
    expects (exists (unsigned x) { x < n })
    proves (exists (unsigned y) { y + 1u <= n && y < n });

// The same letter bound twice: the inner one is meant inside.
law true_inner_binder_hides_the_outer(unsigned x)
    expects (x == 1u)
    proves ((exists (unsigned x) { x == 2u }) && x == 1u);

law false_inner_binder_is_the_outer(unsigned x)
    expects (exists (unsigned x) { x == 2u })
    proves (x == 2u);

law true_implication_from_false(unsigned x)
    proves ((x < x) ==> (1u == 2u));

law false_converse(unsigned x, unsigned y)
    expects ((x == y) ==> (x <= y))
    proves ((x <= y) ==> (x == y));

law true_contrapositive(unsigned x, unsigned y)
    expects ((x < 5u) ==> (y < 5u))
    proves ((y >= 5u) ==> (x >= 5u));

law true_chain(unsigned a, unsigned b, unsigned c)
    expects (forall (unsigned x) { x < a ==> x < b })
    expects (forall (unsigned x) { x < b ==> x < c })
    proves (forall (unsigned x) { x < a ==> x < c });

law false_chain_backward(unsigned a, unsigned b, unsigned c)
    expects (forall (unsigned x) { x < a ==> x < b })
    expects (forall (unsigned x) { x < b ==> x < c })
    proves (forall (unsigned x) { x < c ==> x < a });

} // namespace quantifiers
