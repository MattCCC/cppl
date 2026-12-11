// SPEC: CXXTYPE-004
// A negative value is not a valid @N literal.
law below_zero()
    proves (forall (@N n) { n != -1 });

int main() {
    return 0;
}
