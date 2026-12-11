// SPEC: TEMPLATE-004, COVERAGE-070
// The twin of running_total in fixtures/fold_expressions.cpp. A comma fold
// whose value is used runs every operand in order and yields the last, so the
// result is the count after every addition, not the count it started from.
template <typename T, typename... Rest>
verified unsigned running_total(T first, Rest... rest)
    expects (first <= 100u && ((rest <= 100u) && ...))
    ensures (result == first)
{
    unsigned count = first;
    return ((count += rest), ...);
}

int main() {
    return running_total(1u, 2u, 3u) == 6u ? 0 : 1;
}
