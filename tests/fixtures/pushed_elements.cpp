// SPEC: STDMODEL-012, STDMODEL-013, STDMODEL-015, STDMODEL-018, STDMODEL-025, STDMODEL-027
#include <string>
#include <vector>

verified unsigned separate_copy(unsigned x)
    ensures (result == x)
{
    std::vector<unsigned> original;
    original.push_back(x);
    std::vector<unsigned> copy = original;
    copy[0] = 9u;
    return original[0];
}

verified unsigned appended(unsigned x)
    ensures (result == x)
{
    std::vector<unsigned> values{5u, 6u};
    values.push_back(4u);
    values.push_back(x);
    return values[3];
}

verified unsigned snapshot_element(unsigned x)
    ensures (result == x)
{
    std::vector<unsigned> values{x};
    values.push_back(values[0]);
    values[0] = 0u;
    return values[1];
}

verified unsigned replaced(unsigned x)
    ensures (result == x)
{
    std::vector<unsigned> values{7u};
    values.clear();
    values.push_back(x);
    return values[0];
}

verified char character(char x)
    ensures (result == x)
{
    std::string text;
    text += x;
    return text[0];
}

int main() {
    return separate_copy(2u) == 2u && appended(8u) == 8u && snapshot_element(7u) == 7u && replaced(1u) == 1u &&
                   character('X') == 'X'
               ? 0
               : 1;
}
