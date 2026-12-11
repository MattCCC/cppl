// SPEC: CONSTRUCT-079
// RFC 0022, the V1 verified subset: a verified body may use this construct, a fold
// expression, and it is modeled. Its refused twin is negative/subset/x079_fold_expression.cpp.

template <typename... Values>
verified int probe(Values... values)
    expects (((values >= 0 && values <= 1000) && ...))
    ensures (result == (0 + ... + values))
{
    return (0 + ... + values);
}

int main() {
    return probe(1, 2, 3) == 6 && probe() == 0 ? 0 : 1;
}
