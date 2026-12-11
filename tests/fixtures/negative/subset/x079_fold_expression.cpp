// SPEC: CONSTRUCT-079
// RFC 0022: the refused twin of subset/x079_fold_expression.cpp (fold expression), the
// same program with one thing changed, so the construct is shown modeled rather than
// passed over: each addition the fold expands to owes that it stays within 'int'.

template <typename... Values>
verified int probe(Values... values)
    expects (((values >= 0 && values <= 2147483647) && ...))
    ensures (result == (0 + ... + values))
{
    return (0 + ... + values);
}

int main() {
    return probe(1, 2, 3) == 6 && probe() == 0 ? 0 : 1;
}
