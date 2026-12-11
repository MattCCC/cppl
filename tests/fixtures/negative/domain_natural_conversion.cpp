// SPEC: CXXTYPE-004
// @N(x) owes that x is nonnegative.
law natural_of_int(int x)
    proves (@N(x) >= 0);

int main() {
    return 0;
}
