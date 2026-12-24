// SPEC: LAW-001, FORALL-001, EXISTS-001
// Laws without a written proof: what the machine's numbers make true and what
// they make false.

pure unsigned add(unsigned x, unsigned y) {
    return x + y;
}

law true_successor_differs(unsigned x)
    proves (x + 1u != x);

law false_successor_is_greater(unsigned x)
    proves (x + 1u > x);

law true_successor_is_greater_below_the_limit(unsigned x)
    expects (x < 4294967295u)
    proves (x + 1u > x);

law false_every_number_is_even(unsigned x)
    proves (x % 2u == 0u);

law true_twice_is_even(unsigned x)
    proves ((x + x) % 2u == 0u);

law true_zero_is_least(unsigned x)
    proves (0u <= x);

law false_there_is_a_least_int(int x)
    proves (x > -2147483647 - 1);

law true_order_is_total(int x, int y)
    proves (x < y || y < x || x == y);

law false_order_is_dense(unsigned a, unsigned b)
    expects (a < b)
    proves (exists (unsigned m) { a < m && m < b });

law true_some_number_is_greater(unsigned x)
    expects (x != 4294967295u)
    proves (exists (unsigned y) { x < y });

law false_some_number_is_always_greater(unsigned x)
    proves (exists (unsigned y) { x < y });

law true_sum_in_any_order(unsigned a, unsigned b, unsigned c)
    proves ((a + b) + c == a + (b + c));

law true_product_over_a_sum(unsigned a, unsigned b, unsigned c)
    proves (a * (b + c) == a * b + a * c);

law false_quotient_over_a_sum(unsigned a, unsigned b)
    proves ((a + b) / 2u == a / 2u + b / 2u);

law false_product_of_nonzero_is_nonzero(unsigned a, unsigned b)
    expects (a != 0u && b != 0u)
    proves (a * b != 0u);

law true_mathematical_product_of_nonzero(@Z a, @Z b)
    expects (a != 0 && b != 0)
    proves (a * b != 0);

law true_mathematical_successor(@Z x)
    proves (x + 1 > x);

law true_nested_quantifiers()
    proves (forall (unsigned x) { exists (unsigned y) { x + y == 0u } });

law false_exchanged_quantifiers()
    proves (exists (unsigned y) { forall (unsigned x) { x + y == 0u } });

law true_premise_that_never_holds(unsigned x)
    expects (x < 0u)
    proves (x == 123u);

law false_converse(unsigned x)
    expects (x % 2u == 0u)
    proves (x % 4u == 0u);

law true_definition_unfolds(unsigned x)
    proves (add(x, 0u) == x);

law false_definition_unfolds_to_something_else(unsigned x)
    proves (add(x, 1u) == x);
