// SPEC: CXXTYPE-012
// @N subtraction owes a natural result, and 0 - 1 is not one.
law natural_predecessor()
    proves (forall (@N n) { n - 1 < n });

int main() {
    return 0;
}
