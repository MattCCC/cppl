// SPEC: VERIFIED-030, VERIFIED-031, VERIFIED-039
verified void exchange_values(unsigned& x, unsigned& y)
    ensures (x == old(y) && y == old(x))
{
    unsigned temp = x;
    x = y;
    y = temp;
}

verified void replace_first(unsigned& x, unsigned& y)
    expects (x != y)
    ensures (x == 0u && y == old(y))
{
    x = 0u;
}

verified void repeat_value(bool& x, bool& y)
    expects (x == y)
    ensures (x == old(x) && y == old(y))
{
    y = x;
}

verified void copy_updated(unsigned& a, unsigned& b)
    ensures (a == old(a) + 1u && b == a)
{
    ++a;
    b = a;
}

verified unsigned copy_to_output()
    ensures (result == 2u)
{
    unsigned x = 0u;
    unsigned y;
    copy_updated(x, y);
    copy_updated(y, y);
    return y;
}

int main() {
    unsigned a = 1u;
    unsigned b = 2u;
    unsigned c = 1u;
    exchange_values(a, a);
    exchange_values(a, c);
    exchange_values(a, b);
    if (a != 2u || b != 1u || c != 1u)
        return 1;
    replace_first(a, b);
    bool flag = true;
    bool other = true;
    repeat_value(flag, flag);
    repeat_value(flag, other);
    return a == 0u && b == 1u && flag && other && copy_to_output() == 2u ? 0 : 2;
}
