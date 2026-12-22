// A floating-point comparison is false of NaN in both orders, so it is not its
// complement (SPEC.md PROOF-020). Accepted twin:
// fixtures/complementary_orders.cpp.

proof floating(double f)
    proves (!(f < 1.0) ==> f >= 1.0)
{
    assume above : !(f < 1.0);
    exact above;
}

int main() {
    return 0;
}
