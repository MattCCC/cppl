// The refused twin of fixtures/string_after_cmath.cpp: the same translation
// unit, <cmath> before <string>, with `last_index` claiming one more than its
// result. The std::string model read after <cmath> must still refuse it.
#include <cmath>
#include <cstddef>
#include <string>

// SPEC: STDMODEL-010
verified bool non_empty(const std::string& text)
    ensures (result == (text.size() > 0ul))
{
    return text.size() > 0ul;
}

// SPEC: STDMODEL-010, STDMODEL-013
verified std::size_t last_index(const std::string& text)
    expects (text.size() > 0ul)
    ensures (result + 2ul == text.size())
{
    return text.size() - 1ul;
}

int main() {
    const std::string date = "2024-09";
    return non_empty(date) && last_index(date) == 6ul ? 0 : 1;
}
