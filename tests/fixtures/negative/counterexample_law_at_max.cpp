// SPEC: CEX-001
// `x <= 4294967295u` excludes nothing, and the successor of the greatest value
// wraps to 0. The twin with `x < 4294967295u` is
// successor_of_a_value_below_max_is_larger in fixtures/counterexamples.cpp.

pure unsigned int successor(unsigned int x) {
    return x + 1u;
}

law successor_is_larger(unsigned int x)
    expects (x <= 4294967295u)
    proves (successor(x) > x);

int main() {
    return successor(41u) == 42u ? 0 : 1;
}
