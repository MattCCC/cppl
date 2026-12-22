// Capabilities of a pointer that may be null (SPEC.md VERIFIED-046, RFC 0035).
//
// `p == nullptr || writable(p)` in a precondition states that `p` may be
// written wherever it is not null. The body holds `writable(p)` only on the
// routes a test of `p` against `nullptr` selects where it is not, and a caller
// owes it only of a pointer that may not be null. Each function is the
// accepted twin of a refusal in
// tests/fixtures/negative/nullable_capabilities_refused.cpp, refused by
// tests/negative/nullable_capabilities.sh. `main` runs every function.

// SPEC: VERIFIED-046
verified void clear_flag(bool* out)
    expects (out == nullptr || writable(out))
{
    if (out != nullptr) {
        *out = false;
    }
}

verified int odd_into(int value, bool* odd)
    expects (odd != nullptr ==> writable(odd))
    ensures (result == value)
{
    if (nullptr == odd) {
        return value;
    }
    *odd = value % 2 != 0;
    return value;
}

verified int product_into(int a, int b, bool* nonzero)
    expects (a >= 0 && a <= 1000 && b >= 0 && b <= 1000 && (nonzero == nullptr || writable(nonzero)))
    ensures (result == a * b)
{
    if (nonzero != nullptr) {
        *nonzero = false;
    }
    const int product = a * b;
    if (product != 0 && nonzero != nullptr) {
        *nonzero = true;
    }
    return product;
}

verified void set_unless_null(bool* flag)
    expects (nullptr == flag || writable(flag))
{
    if (!(flag == nullptr)) {
        *flag = true;
    }
}

verified void passed_on(bool* flag)
    expects (flag == nullptr || writable(flag))
{
    clear_flag(flag);
}

verified void handed_storage(bool* flag)
    expects (writable(flag))
{
    *flag = true;
    clear_flag(flag);
}

int main() {
    bool flag = true;
    clear_flag(&flag);
    clear_flag(nullptr);
    if (flag || odd_into(3, &flag) != 3 || !flag || odd_into(4, nullptr) != 4) {
        return 1;
    }
    if (product_into(6, 7, &flag) != 42 || !flag || product_into(0, 7, &flag) != 0 || flag ||
        product_into(2, 3, nullptr) != 6) {
        return 2;
    }
    set_unless_null(&flag);
    set_unless_null(nullptr);
    if (!flag) {
        return 3;
    }
    passed_on(&flag);
    passed_on(nullptr);
    if (flag) {
        return 4;
    }
    handed_storage(&flag);
    return flag ? 5 : 0;
}
