// The twin of definedness.cpp without the upper bound on `x`: the program
// requires the multiplication to be defined (MEM-063), the kernel cannot prove
// it, so the function is not covered, the reason names the rule and the
// operation, and no object is written.
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

int definedness_unbounded(int x, int d)
{
    if (0 <= x && d > 0) {
        int y = x * 2 + 1;
        y += 3;
        ++y;
        return y / d;
    }
    return 0;
}
