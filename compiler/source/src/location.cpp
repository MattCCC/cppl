#include "cppl/source/location.hpp"

#include "cppl/source/line_directive.hpp"

#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>

namespace cppl::source {

// SPEC: ERASE-017, ERASE-018. Use fixed-width octal so an adjacent
// digit belongs to the filename. A pair of question marks must never
// start a trigraph when the caller enables them.
std::string line_directive(std::uint32_t line, std::string_view file) {
    if (line == 0 || file.empty())
        return {};
    std::string directive = "#line " + std::to_string(line) + " \"";
    for (const char character : file) {
        const auto byte = static_cast<unsigned char>(character);
        if (byte < 32 || byte >= 127 || character == '?') {
            directive.push_back('\\');
            for (const auto shift : {6, 3, 0})
                directive.push_back(static_cast<char>('0' + ((byte >> shift) & 7)));
        } else {
            if (character == '\\' || character == '"')
                directive.push_back('\\');
            directive.push_back(character);
        }
    }
    directive += "\"\n";
    return directive;
}

std::string describe(const SourceLocation& location) {
    if (!location.is_valid()) {
        return "<unknown location>";
    }
    std::string text = location.file;
    text += ":";
    text += std::to_string(location.line);
    if (location.column != 0) {
        text += ":";
        text += std::to_string(location.column);
    }
    return text;
}

} // namespace cppl::source
