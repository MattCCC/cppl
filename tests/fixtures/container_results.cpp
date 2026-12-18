// SPEC: STDMODEL-006, STDMODEL-007, STDMODEL-012, STDMODEL-013,
// STDMODEL-015, STDMODEL-018, STDMODEL-021, STDMODEL-022, STDMODEL-023
#include <cstddef>
#include <string>
#include <vector>

verified std::string filled(std::size_t n, char c)
    ensures (result.size() == n)
{
    std::string text(n, c);
    return text;
}

verified std::size_t padded(std::size_t n)
    ensures (result == n)
{
    auto text = filled(n, '\0');
    return text.length();
}

verified std::vector<unsigned> extended(std::vector<unsigned> data)
    expects (data.size() == 1ul)
    ensures (result.size() == 2ul)
{
    data.push_back(9u);
    return data;
}

verified unsigned separate()
    ensures (result == 12u)
{
    std::vector<unsigned> data{7u};
    auto copy = extended(data);
    copy[1] = 5u;
    return data[0] + copy[1];
}

verified std::vector<unsigned> replace(std::vector<unsigned>& before)
    ensures (before.empty() && result.size() == 1ul)
{
    before.clear();
    std::vector<unsigned> after{2u};
    return after;
}

verified std::size_t replaced()
    ensures (result == 1ul)
{
    std::vector<unsigned> data{3u, 4u};
    const auto fresh = replace(data);
    return fresh.size() + data.size();
}

int main() {
    return filled(4, 'x') == "xxxx" && padded(0) == 0 && padded(7) == 7 && separate() == 12u && replaced() == 1 ? 0 : 1;
}
