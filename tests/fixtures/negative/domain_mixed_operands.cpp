// SPEC: CXXTYPE-012
// No implicit conversion relates @N and @Z: @Z(n) writes the one meant here.
law mixed()
    proves (forall (@Z z, @N n) { z + n == n + z });

int main() {
    return 0;
}
