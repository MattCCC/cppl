// SPEC: CXXTYPE-004
// Division of @Z is defined only for a nonzero divisor.
law divided(@Z a, @Z b)
    proves (a / b == a / b);

int main() {
    return 0;
}
