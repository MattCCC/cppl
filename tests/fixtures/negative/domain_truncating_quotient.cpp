// SPEC: CXXTYPE-011
// Division of @Z truncates toward zero: -3 / 2 * 2 is -2, above -3.
law floored()
    proves (forall (@Z a) { a / 2 * 2 <= a });

int main() {
    return 0;
}
