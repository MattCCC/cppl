// The twin of loop_signed.cpp whose second counter steps by two. The ordinary
// verification proves `j + 2` defined from the loop's invariant `j == 2 * i`,
// a relation the certificate producer does not propose (SPEC.md MEM-061): it
// keeps at the loop's head what every route into it entails of the bounds and
// equalities the entry gives, the loop's condition, and the order, equality
// and sum of two counters, and the bound `j` has at the entry is one the back
// edge does not bring. The kernel cannot prove the addition defined there
// (MEM-063), the function is not covered, the reason names the addition, the
// loop's head and the route, and no object is written.
verified int doubled(int n)
    ensures (result >= 0)
{
    if (n < 0)
        return 0;
    if (n > 1000)
        return 0;
    int j = 0;
    for (int i = 0; i < n; ++i)
        invariant (0 <= i && i <= n && j == 2 * i)
        decreases (static_cast<unsigned>(n - i))
    {
        j = j + 2;
    }
    return j;
}
