// SPEC: ARITH-006, DEFINEDBEHAVIOR-001
// -100000 * 50000 is -5000000000, past `INT_MIN`: the product is owed to stay
// within `int`, and these ranges do not keep it there. The twin over
// [-100, 100] x [-50, 50] is signed_product in fixtures/nonlinear_arithmetic.cpp.
verified int signed_product_too_wide(int x, int y)
    expects (x >= -100000 && x <= 100000 && y >= -50000 && y <= 50000)
    ensures (result == x * y)
{
    return x * y;
}

int main() {
    return signed_product_too_wide(0, 0);
}
