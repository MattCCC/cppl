// SPEC: TEMPLATE-004, COVERAGE-070, ARITH-006
// The twin of signed_total in fixtures/fold_expressions.cpp with each element's
// upper bound raised to the greatest `int`: the fold expands to
// `values...[0] + (values...[1] + 0)`, and the outer addition owes that it
// stays within `int`, which the bounds no longer give.
template <typename... Values>
verified int signed_total(Values... values)
    expects (((values >= -1000 && values <= 2147483647) && ...))
    ensures (result == (values + ... + 0))
{
    return (values + ... + 0);
}

int main() {
    return signed_total(-5, 3) == -2 && signed_total() == 0 ? 0 : 1;
}
