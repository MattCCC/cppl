// SPEC: STDMODEL-014, STDMODEL-015, STDMODEL-016, STDMODEL-017, STDMODEL-025
#include <cstddef>
#include <span>
#include <vector>

verified std::size_t inspect(std::span<const unsigned> in)
    expects (readable(in))
    ensures (result == in.size())
{
    return in.size();
}

verified std::size_t no_grant(std::span<unsigned> in)
    ensures (true)
{
    return inspect(in);
}

verified std::size_t wrong_grant(std::span<unsigned> a, std::span<unsigned> b)
    expects (readable(a))
    ensures (true)
{
    return inspect(b);
}

verified std::size_t stale()
    ensures (true)
{
    std::vector<unsigned> v{1u};
    std::span<unsigned> view(v);
    v.push_back(2u);
    return inspect(view);
}

verified unsigned read_one(const unsigned* p)
    expects (readable(p, 1ul))
    ensures (true)
{
    return p[0];
}

verified unsigned temporary_data(std::span<unsigned> in)
    ensures (true)
{
    return read_one(std::span<const unsigned>(in).data());
}

verified std::vector<unsigned> clear_and_return(std::vector<unsigned>& v)
    ensures (v.empty())
{
    v.clear();
    std::vector<unsigned> fresh;
    return fresh;
}

verified std::size_t stale_after_result()
    ensures (true)
{
    std::vector<unsigned> v{1u};
    std::span<unsigned> saved(v);
    auto result_data = clear_and_return(v);
    return inspect(saved);
}
