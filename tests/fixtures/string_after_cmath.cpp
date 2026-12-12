// A standard type is modeled by which declaration it is, whatever header
// declared it first (RFC 0020 §1, SPEC.md STDMODEL-010). With libstdc++,
// <cmath> declares std::char_traits first, inside an `extern "C++"` block,
// which declares into namespace std all the same (C++ [dcl.link]). This file
// includes <cmath> before <string>, as any translation unit may. Driven by
// e2e/include_orders.sh.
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
    ensures (result + 1ul == text.size())
{
    return text.size() - 1ul;
}

int main() {
    const std::string date = "2024-09";
    return non_empty(date) && last_index(date) == 6ul ? 0 : 1;
}
