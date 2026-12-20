#pragma once
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proposition.hpp"

#include <cstddef>
#include <string_view>
#include <vector>

namespace cppl::artifact::detail {
inline constexpr std::size_t kDepth = 32;

bool identifier(const SchemaNode& n);
SchemaNode read_schema(std::string_view certificate);
void check_nominals(const SchemaNode& law);
void check_inductive(const SchemaNode& type);
kernel::Proposition scalar_goal(const SchemaNode& law, const std::vector<SchemaClaim>& prefix);
kernel::Proposition observed_goal(const std::vector<SchemaNode>& context, const std::vector<SchemaNode>& guards,
                                  const std::vector<SchemaNode>& hypotheses, const SchemaNode& body);
void complete_group(const std::vector<SchemaClaim>& prefix, const SchemaNode* next);
} // namespace cppl::artifact::detail
