// Refused twin of fixtures/counterexamples.cpp (tests/negative/refused_twins.sh): the same
// program, except that below_max_plus_one's precondition excludes nothing, so
// `x + 1` may pass INT_MAX, and the diagnostic names the value where it does.
// Claims that hold up to the edge of their types (SPEC.md CEX-001, CEX-002).
//
// Each is the accepted half of a program one step past the edge: the twin in
// fixtures/negative/twins/counterexamples.cpp, and the programs
// tests/negative/counterexamples.sh refuses, whose diagnostics name the values
// at which the claim is false. A claim that holds is proven here and gets no
// counterexample, since none exists. `main` runs every function at the edge.

#include <climits>

verified int below_max_plus_one(int x)
    expects (x <= INT_MAX)
    ensures (result == x + 1)
{
    return x + 1;
}

verified int sum_of_small(int x, int y)
    expects (x >= 0 && x <= 1000000 && y >= 0 && y <= 1000000)
    ensures (result == x + y)
{
    return x + y;
}

verified int ratio(int x, int y)
    expects (y > 0)
    ensures (result == x / y)
{
    return x / y;
}

pure unsigned int successor(unsigned int x) {
    return x + 1u;
}

law successor_of_a_value_below_max_is_larger(unsigned int x)
    expects (x < 4294967295u)
    proves (successor(x) > x);

int main() {
    const int edge = below_max_plus_one(INT_MAX - 1);
    const int sum = sum_of_small(1000000, 1000000);
    const int quotient = ratio(INT_MIN, 1);
    return edge == INT_MAX && sum == 2000000 && quotient == INT_MIN && successor(41u) == 42u ? 0 : 1;
}
