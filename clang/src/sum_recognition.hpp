#pragma once

#include "cppl/clang/ast.hpp"
#include "sum_types.hpp"

#include <clang-c/Index.h>
#include <cstdint>
#include <optional>
#include <string_view>

namespace cppl::clangbridge::detail::sums {

CXType value_type(CXType type);
bool comparable_composite(const Type& type, CXType written, unsigned depth = 0);
bool is_standard_class(CXType type, std::string_view name);
std::optional<std::uint32_t> alternative_of(CXType variant, CXType wanted);
std::optional<std::uint32_t> emplaced_alternative(const SumCall& call, CXCursor cursor);
std::optional<std::uint32_t> named_alternative(CXCursor callee, CXType variant);
std::optional<std::uint32_t> named_payload(const SumCall& call, bool arrow);

} // namespace cppl::clangbridge::detail::sums
