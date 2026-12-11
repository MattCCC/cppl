// SPEC: CXXTYPE-004
// @Z has the operations SPEC.md 19.1 gives it and no bits: a shift or a bit
// operation on it is not one of them.
law shifted(@Z z)
    proves (z << 1 == z * 2);

law masked(@Z z, @Z w)
    proves ((z & w) == (w & z));

int main() {
    return 0;
}
