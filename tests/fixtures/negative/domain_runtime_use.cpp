// SPEC: CXXTYPE-004, CXXTYPE-013
// A mathematical domain has no runtime representation, so a body cannot hold one.
int runtime() {
    @Z z = @Z(3);
    return 0;
}

int main() {
    return runtime();
}
