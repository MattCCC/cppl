// SPEC: PROOF-020 EQ-004 PROOF-012 PROOF-008
// A comparison of two integers and the comparison stating the same order are
// one proposition in conversion: `!(a >= b)` is `a < b`, and `a > b` is
// `b < a`. Each conversion is linear arithmetic the kernel checks. The refused
// twin is `fixtures/negative/complementary_orders.cpp`.

#include <iostream>

proof below_five(unsigned x)
    proves (!(x >= 5u) ==> x < 5u)
{
    assume below : !(x >= 5u);
    exact below;
}

proof at_least_five(int x)
    proves (!(x < 5) ==> x >= 5)
{
    assume above : !(x < 5);
    exact above;
}

proof back_again(unsigned x)
    proves (x < 5u ==> !(x >= 5u))
{
    assume below : x < 5u;
    exact below;
}

proof swapped(unsigned x)
    proves (!(x >= 5u) ==> 5u > x)
{
    assume below : !(x >= 5u);
    exact below;
}

proof mathematical(@Z x, @Z y)
    proves (!(x <= y) ==> y < x)
{
    assume above : !(x <= y);
    exact above;
}

// The premise as the goal states it, named as the complementary order.
proof named_complement(unsigned x)
    proves (!(x >= 5u) ==> x < 5u)
{
    assume below : x < 5u;
    exact below;
}

// A binding that states the complementary order of a premise.
proof bound_complement(int x)
    proves (!(x > 3) ==> x <= 3)
{
    assume small : !(x > 3);
    let bounded : x <= 3 = small;
    exact bounded;
}

// Beneath a quantifier and an implication.
proof quantified_complement(unsigned k)
    proves ((forall (unsigned y) { !(y >= k) ==> y + 0u < k }) ==> (forall (unsigned y) { y < k ==> y + 0u < k }))
{
    assume all : forall (unsigned y) { !(y >= k) ==> y + 0u < k };
    exact all;
}

// A Law whose premise is the complement of what the caller knows.
law small_step(unsigned x)
    expects (x < 5u)
    proves (x + 1u <= 5u);

proof step_from_complement(unsigned x)
    proves (!(x >= 5u) ==> x + 1u <= 5u)
{
    assume below : !(x >= 5u);
    exact small_step(x);
}

int main() {
    std::cout << "orders\n";
    return 0;
}
