#pragma once

#include "cppl/artifact/evidence.hpp"

#include <cstddef>
#include <vector>

namespace cppl::artifact::detail {
inline constexpr std::size_t kSlots = 64;
inline constexpr std::size_t kNodes = 1024;

struct Invalid {
    const char* message;
};

SchemaNode rebase(const SchemaNode& expression, std::size_t prefix, std::size_t target,
                  const SchemaNode* argument = nullptr);
SchemaNode remove_unused_binder(const SchemaNode& body, std::size_t slot);
enum class Projection { None, Finite, Unit, Components, Unpack, Supply };
struct QuantifierPlan {
    Projection mode;
    SchemaNode supplied{};
};
QuantifierPlan unwrap_projection(SchemaNode& edge, bool structural);
void project_finite(std::size_t scope, std::vector<SchemaNode>& premises, SchemaNode& goal, bool unit_bounds);
void quantify(std::vector<SchemaNode>& context, std::vector<SchemaNode>& premises, SchemaNode& goal, bool numeric,
              const QuantifierPlan& plan);

} // namespace cppl::artifact::detail
