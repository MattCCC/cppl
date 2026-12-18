// SPEC: STDMODEL-002, STDMODEL-014, STDMODEL-016, STDMODEL-017,
// STDMODEL-018, STDMODEL-024, STDMODEL-025, STDMODEL-026
#include <cstddef>
#include <span>
#include <string>
#include <vector>

verified std::size_t inspect(std::span<const unsigned> in)
    expects (readable(in))
    ensures (result == in.size())
{
    if (!in.empty()) {
        const unsigned first = in[0];
    }
    return in.size();
}

verified std::size_t forward(std::span<unsigned> in)
    expects (readable(in))
    ensures (result == in.size())
{
    return inspect(in);
}

verified std::size_t from_local()
    ensures (result == 2ul)
{
    std::vector<unsigned> numbers{1u, 2u};
    std::span<unsigned> view(numbers);
    numbers[1] = 4u;
    return inspect(std::span<const unsigned>(view));
}

verified std::size_t characters(std::span<const char> in)
    expects (readable(in))
    ensures (result == in.size())
{
    return in.size();
}

verified std::size_t from_string(std::size_t n)
    ensures (result == n)
{
    std::string text(n, 'a');
    std::span<char> view(text);
    return characters(view);
}

int main() {
    std::vector<unsigned> v{2u, 3u, 4u};
    return forward(v) == 3 && forward({}) == 0 && from_local() == 2 && from_string(0) == 0 && from_string(9) == 9 ? 0
                                                                                                                  : 1;
}
