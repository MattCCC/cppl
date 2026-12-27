// SPEC: STDMODEL-010, STDMODEL-012, STDMODEL-016, STDMODEL-018, STDOBL-018
#include <cstddef>
#include <string_view>

using View = std::string_view;

verified char read_at(View text, std::size_t i)
    expects (readable(text) && i < text.size())
    ensures (result == result)
{
    return text[i];
}

verified char first_character(View text)
    expects (readable(text))
    expects (!text.empty())
    ensures (result == result)
{
    return read_at(text, 0u);
}

verified bool repeated(View text, std::size_t i)
    expects (readable(text) && i < text.size())
    ensures (result)
{
    const char saved = text[i];
    return saved == text[i];
}

verified std::size_t length_only(View text)
    ensures (result == text.size())
{
    return text.length();
}

int main() {
    const View part("xy\0z", 4);
    return first_character(part) != 'x' || read_at(part, 2) != '\0' || read_at(part, 3) != 'z' ||
           !repeated(part, 1) || length_only({}) != 0;
}
