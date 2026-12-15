#pragma once

#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::frontend::detail {

struct EqualitySyntax {
    source::ByteSpan type;
    source::ByteSpan arguments;
    source::SourceLocation arguments_location;
};

std::optional<EqualitySyntax> equality_syntax(const TokenStream& stream, source::ByteSpan expression);
bool contains_formal_equality(const TokenStream& stream, source::ByteSpan expression);
std::pair<std::size_t, std::size_t> token_range(const TokenStream& stream, source::ByteSpan expression);
std::size_t matching(const std::vector<Token>& tokens, std::size_t begin, std::size_t end);
source::ByteSpan span_of(const std::vector<Token>& tokens, std::size_t begin, std::size_t end);
std::string copied(const TokenStream& stream, source::ByteSpan expression);

} // namespace cppl::frontend::detail
