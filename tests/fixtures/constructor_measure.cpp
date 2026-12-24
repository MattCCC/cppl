// SPEC: CLASS-019, CLASS-020, CONTRACT-011, CONTRACT-012, TERMINATION-008.
// The constructor has the parameter on entry. The destructor can take an
// entry snapshot of the initialized base member.
struct Base {
    unsigned value;
    verified explicit Base(unsigned n)
        ensures (value == n)
        decreases (@N(n))
        : value(n)
    {}
    verified ~Base()
        expects (value < 10u)
        ensures (old(value) < 10u)
        decreases (value)
    {}
};
struct Counter : Base {
    verified explicit Counter(unsigned n)
        expects (n < 10u)
        ensures (value == n)
        decreases (n)
        : Base(n)
    {}
    verified Counter(unsigned n, bool)
        expects (n < 10u)
        ensures (value == n)
        decreases (n, @N(n) + 1)
        : Counter(n)
    {}
};
verified unsigned measured(unsigned n)
    expects (n < 10u)
    ensures (result == n)
    decreases (n)
{
    Counter counter(n, true);
    return counter.value;
}
int main() {
    return measured(4u) == 4u ? 0 : 1;
}
