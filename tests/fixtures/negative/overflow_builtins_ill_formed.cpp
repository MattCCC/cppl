// Checked arithmetic builtins Clang itself refuses (SPEC.md ARITH-016): an
// enumeration object to store into and a floating operand. No verified
// meaning is given to them; tests/negative/overflow_builtins.sh pins each
// error.

enum class Level { low, high };

verified bool into_enum(int a, int b) {
    Level sum = Level::low;
    return __builtin_add_overflow(a, b, &sum);
}

verified bool floating(double a, int b) {
    int sum = 0;
    return __builtin_add_overflow(a, b, &sum);
}

int main() {
    return 0;
}
