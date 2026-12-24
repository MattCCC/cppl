// The mathematical integers have no greatest value, the natural numbers a least
// one, and a value of a machine type is the integer it stands for: what holds of
// `@Z` need not hold of `int`, nor the other way round.
//
// SPEC: CXXTYPE-011, CXXTYPE-012, ARITH-001, FORALL-001, EXISTS-001

namespace integers {

law true_there_is_a_greater_integer(@Z x)
    proves (exists (@Z y) { y > x });

law false_there_is_a_greater_int(int x)
    proves (exists (int y) { y > x });

law true_there_is_a_smaller_integer(@Z x)
    proves (exists (@Z y) { y < x });

law false_there_is_a_smaller_natural(@N x)
    proves (exists (@N y) { y < x });

law true_naturals_are_not_negative(@N x)
    proves (@Z(x) >= 0);

law false_integers_are_not_negative(@Z x)
    proves (x >= 0);

law true_nothing_between_neighbours(@Z x, @Z y)
    expects (x < y && y < x + 2)
    proves (y == x + 1);

law false_something_between_neighbours(@Z x)
    proves (exists (@Z y) { x < y && y < x + 1 });

law true_square_is_not_negative(@Z x)
    proves (x * x >= 0);

law false_square_is_greater(@Z x)
    proves (x * x > x);

law true_product_sign(@Z x, @Z y)
    expects (x < 0 && y < 0)
    proves (x * y > 0);

law false_order_survives_multiplication(@Z x, @Z y, @Z k)
    expects (x < y)
    proves (x * k < y * k);

law true_order_survives_a_positive_factor(@Z x, @Z y, @Z k)
    expects (x < y && k > 0)
    proves (x * k < y * k);

// Division truncates toward zero, as in C++.
law true_quotient_and_remainder(@Z a, @Z b)
    expects (b != 0)
    proves (a == b * (a / b) + a % b);

law false_quotient_rounds_down(@Z a)
    expects (a < 0)
    proves (a / 2 * 2 <= a);

law true_remainder_has_the_sign_of_the_dividend(@Z a, @Z b)
    expects (b != 0 && a >= 0)
    proves (a % b >= 0);

law false_remainder_is_never_negative(@Z a, @Z b)
    expects (b > 0)
    proves (a % b >= 0);

// Machine numbers read as integers.
law true_unsigned_is_bounded(unsigned x)
    proves (@Z(x) >= 0 && @Z(x) <= 4294967295);

law true_sum_of_two_is_exact_as_integers(unsigned x, unsigned y)
    expects (@Z(x) + @Z(y) <= 4294967295)
    proves (@Z(x + y) == @Z(x) + @Z(y));

law false_sum_of_two_is_always_exact(unsigned x, unsigned y)
    proves (@Z(x + y) == @Z(x) + @Z(y));

law true_difference_wraps_by_the_modulus(unsigned x, unsigned y)
    expects (x < y)
    proves (@Z(x - y) == @Z(x) - @Z(y) + 4294967296);

law true_int_is_injective(int x, int y)
    expects (@Z(x) == @Z(y))
    proves (x == y);

law false_every_integer_is_an_int(@Z z)
    proves (exists (int x) { @Z(x) == z });

law true_linear_combination(@Z x, @Z y)
    expects (2 * x + 3 * y == 12 && x - y == 1)
    proves (x == 3 && y == 2);

law false_parity_is_decided_by_a_sum(@Z x, @Z y)
    expects (2 * x + 2 * y == 6)
    proves (x == 3);

law true_no_solution_in_integers(@Z x)
    proves (2 * x != 7);

law false_no_solution_in_integers(@Z x)
    proves (2 * x != 8);

} // namespace integers
