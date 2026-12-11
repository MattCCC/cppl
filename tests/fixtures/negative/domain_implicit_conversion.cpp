// SPEC: CXXTYPE-007
// No implicit conversion relates a machine integer to @Z: `x` must be written @Z(x).
law mixed(int x)
    proves (forall (@Z z) { z + x == x + z });

int main() {
    return 0;
}
