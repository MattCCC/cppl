// SPEC: CXXTYPE-005
// `@Seq` is a family: without its element type it names no domain.
law sequences()
    proves (forall (@Seq s) { true });

int main() {
    return 0;
}
