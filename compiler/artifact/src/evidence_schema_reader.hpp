#pragma once
#include "cppl/artifact/evidence.hpp"

#include <cstddef>
#include <string_view>

namespace cppl::artifact::detail {
inline constexpr std::size_t kDepth = 32;

bool identifier(const SchemaNode& n);
SchemaNode read_schema(std::string_view certificate);
void check_nominals(const SchemaNode& law);
void check_inductive(const SchemaNode& type);
} // namespace cppl::artifact::detail
