// SPEC: VERIFIED-046, VERIFIED-038, CONTRACTCOMP-004, DEFINEDBEHAVIOR-008.
// The pointer value is passed to the callee even on the empty route.
verified unsigned sample(const unsigned* p)
    expects (nullptr != p ==> readable(p))
    ensures ((p != nullptr || result == 0u) && result <= 7u)
{
    if (p == nullptr)
        return 0u;
    return p[0] % 8u;
}

verified void clear(bool* flag)
    expects (flag == nullptr || writable(flag))
{
    if (flag != nullptr)
        *flag = false;
}

verified unsigned adjust(unsigned x, unsigned* out)
    expects (x <= 8u && (out == nullptr || writable(out)))
    ensures (result == x + 1u)
{
    if (out != nullptr)
        out[0] = x;
    return x + 1u;
}

verified unsigned empty()
    ensures (result == 0u)
{
    clear(nullptr);
    return sample((nullptr));
}

verified unsigned two_arguments(const unsigned* p)
    expects (readable(p))
    ensures (result <= 8u)
{
    const unsigned x = sample(p);
    adjust(9u, nullptr);
    return adjust(x, nullptr);
}

verified unsigned repeated()
    ensures (result == 1u)
{
    const unsigned x = sample(nullptr);
    return adjust(x, nullptr);
}

int main() {
    unsigned value = 14u;
    bool flag = true;
    clear(&flag);
    if (flag || empty() != 0u || repeated() != 1u || two_arguments(&value) != 7u || value != 14u)
        return 1;
    return adjust(7u, &value) == 8u && value == 7u ? 0 : 2;
}
