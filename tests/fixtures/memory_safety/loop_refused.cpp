// The twins of loop_once.cpp. `stale_read` reads through its pointer after
// the block whose object it designates has ended, and the resource checker
// refuses the read (MEM-013). `counted` is memory-safe, but its loop may begin
// another iteration, and no proof that it ends reaches the profile, so it is
// refused by name at the loop's head (SPEC.md MEM-060).
verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

int stale_read(int a) {
    int* p = &a;
    int v = 0;
    while (a != 0) {
        {
            int x = a;
            p = &x;
        }
        v = *p;
        p = &a;
        break;
    }
    return v;
}

unsigned counted(unsigned n) {
    unsigned total = 0u;
    for (unsigned i = 0u; i < n; i = i + 1u)
        total = total + i;
    return total;
}
