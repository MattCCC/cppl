// Signed arithmetic in a function that is not `verified`: the compile lowers
// its body, the program requires the definedness of each operation, the
// increment and the compound assignment (MEM-063), and the kernel proves each
// from the tests before it, so the function is covered. The verified function
// makes the unit one the compile verifies. The refused twin is
// definedness_unbounded.cpp.
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

int definedness(int x, int d)
{
    if (0 <= x && x < 1000 && d > 0) {
        int y = x * 2 + 1;
        y += 3;
        ++y;
        return y / d;
    }
    return 0;
}
