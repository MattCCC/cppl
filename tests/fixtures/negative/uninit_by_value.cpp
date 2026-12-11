// Passing by value reads the local.

verified unsigned same(unsigned v)
    ensures (result == v)
{
    return v;
}

verified unsigned passed(unsigned y)
    ensures (result == result)
{
    unsigned x;
    return same(x);
}

int main() {
    return static_cast<int>(passed(0u)) * 0;
}
