// A variable index may select an element nothing assigned.

verified unsigned selected(unsigned i)
    expects (i < 2u)
    ensures (result == 1u)
{
    unsigned a[2];
    a[0] = 1u;
    return a[i];
}

int main() {
    return static_cast<int>(selected(0u));
}
