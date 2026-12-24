#include "call_variants.hpp"

#include "cppl/driver/options.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "target.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {

namespace {

// Whether `text` says `#pragma omp ... variant`: `declare variant`, what opens a
// region of them, and either spelled as one word.
bool declares_variant(std::string_view text) {
    const std::size_t pragma = text.find("pragma");
    if (pragma == std::string_view::npos) {
        return false;
    }
    std::string_view rest = text.substr(pragma + 6);
    rest.remove_prefix(std::min(rest.find_first_not_of(" \t"), rest.size()));
    return rest.starts_with("omp") && rest.contains("variant");
}

// The first `[[...]]` that names OpenMP's attributes and a variant.
std::optional<CallVariant> variant_attribute(const frontend::TokenStream& stream) {
    const auto& tokens = stream.tokens();
    for (std::size_t at = 0; at + 1 < tokens.size(); ++at) {
        if (!tokens[at].is_punctuator("[") || !tokens[at + 1].is_punctuator("[")) {
            continue;
        }
        bool openmp = false;
        bool variant = false;
        std::size_t end = at + 2;
        for (int open = 2; end < tokens.size() && open > 0; ++end) {
            open += tokens[end].is_punctuator("[") ? 1 : tokens[end].is_punctuator("]") ? -1 : 0;
            openmp = openmp || tokens[end].is_identifier("omp");
            variant = variant || tokens[end].text.contains("variant");
        }
        if (openmp && variant) {
            const std::size_t start = tokens[at].span.offset;
            const source::ByteSpan written{start, tokens[end - 1].span.offset + tokens[end - 1].span.length - start};
            return CallVariant{std::string(stream.spelling(written)), stream.location_of(tokens[at])};
        }
    }
    return std::nullopt;
}

// The first directive that declares a variant.
std::optional<CallVariant> variant_directive(const frontend::TokenStream& stream) {
    for (const frontend::Directive& directive : stream.directives()) {
        const std::string_view text = stream.spelling(directive.span);
        if (!declares_variant(text)) {
            continue;
        }
        CallVariant found{std::string(text.substr(0, text.find_last_not_of(" \t\r\n") + 1)), {}};
        const auto behind = std::ranges::upper_bound(stream.tokens(), directive.span.offset, {},
                                                     [](const frontend::Token& token) { return token.span.offset; });
        if (behind != stream.tokens().end()) {
            found.location = stream.location_of(*behind);
        }
        return found;
    }
    return std::nullopt;
}

} // namespace

std::optional<CallVariant> declared_variant(const std::string& clang, const std::vector<std::string>& arguments,
                                            Language language, const frontend::TokenStream& stream) {
    std::optional<CallVariant> found = variant_directive(stream);
    if (!found.has_value()) {
        found = variant_attribute(stream);
    }
    if (!found.has_value()) {
        return std::nullopt;
    }
    // `-fopenmp-simd` turns the directives on and defines no `_OPENMP`. What
    // both do is give the unit OpenMP's attributes.
    const std::optional<std::string> answer =
        expansion_of(clang, arguments, language, "#if __has_cpp_attribute(omp::directive)\non\n#else\noff\n#endif\n");
    return answer == "off" ? std::nullopt : found;
}

} // namespace cppl::driver::detail
