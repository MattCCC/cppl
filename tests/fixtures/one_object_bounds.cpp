// SPEC: VERIFIED-037, VERIFIED-038, VERIFIED-043, VERIFIED-046, VERIFIED-047.
// A capability without a count covers exactly the first complete object.
struct Item {
    unsigned count;
    unsigned weight;

    verified unsigned total() const
        ensures (result == count + weight)
    {
        return count + weight;
    }
};

verified unsigned first(const Item* items)
    expects (readable(items))
    ensures (result <= 7u)
{
    return items[0].total() % 8u;
}

verified unsigned read_zero(const unsigned* p, int i)
    expects (readable(p) && i == 0)
    ensures (result <= 7u)
{
    return p[i] % 8u;
}

verified unsigned write_zero(unsigned* p, unsigned i)
    expects (writable(p) && readable(p) && i == 0u)
    ensures (result == 12u)
{
    p[i] = 12u;
    return p[i];
}

verified unsigned wide_index(const unsigned* p, unsigned n)
    expects (readable(p, n) && n > 256u)
    ensures (result <= 7u)
{
    return p[256] % 8u;
}

verified unsigned maybe_read(const unsigned* p)
    expects (nullptr != p ==> readable(p))
    ensures (result <= 7u)
{
    return p == nullptr || p[0] > 7u ? 0u : p[0];
}

verified bool nonzero(const unsigned* p)
    expects (p == nullptr || readable(p))
    ensures (result || !result)
{
    return p != nullptr && p[0] != 0u;
}

verified unsigned optional_index(const unsigned* p, unsigned i)
    expects ((nullptr == p || readable(p)) && i == 0u)
    ensures (result <= 7u)
{
    return p != nullptr ? p[i] % 8u : 0u;
}

verified void optional_write(unsigned* p)
    expects (p != nullptr ==> writable(p))
{
    if (!(nullptr != p))
        return;
    p[0] = 5u;
}

int main() {
    unsigned values[257]{};
    values[256] = 18u;
    if (wide_index(values, 257u) != 2u)
        return 4;
    Item item{8u, 3u};
    unsigned value = 14u;
    if (first(&item) != 3u || read_zero(&value, 0) != 6u || write_zero(&value, 0u) != 12u || value != 12u)
        return 1;
    optional_write(nullptr);
    if (maybe_read(nullptr) || nonzero(nullptr) || optional_index(nullptr, 0u) || maybe_read(&value))
        return 2;
    optional_write(&value);
    return value == 5u && maybe_read(&value) == value && nonzero(&value) && optional_index(&value, 0u) == value ? 0 : 3;
}
