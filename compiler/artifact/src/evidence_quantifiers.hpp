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
void quantify(std::vector<SchemaNode>& context, std::vector<SchemaNode>& premises, SchemaNode& goal, bool numeric);

} // namespace cppl::artifact::detail
