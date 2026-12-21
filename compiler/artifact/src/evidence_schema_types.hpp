#pragma once
#include "cppl/artifact/evidence.hpp"
#include "evidence_quantifiers.hpp"

#include <cstddef>
#include <string_view>
#include <vector>

namespace cppl::artifact::detail {
inline void require(bool ok, const char* message = "invalid typed Law certificate") {
    if (!ok)
        throw Invalid{message};
}

inline bool shape(const SchemaNode& n, std::string_view tag, std::size_t size) {
    return n.tag == tag && n.slot == 0 && n.parts.size() == size;
}
inline bool slot(const SchemaNode& n, std::string_view tag, std::size_t size) {
    return n.tag == tag && n.parts.empty() && n.slot < size;
}

inline const SchemaNode& lookup(const std::vector<SchemaNode>& context, std::size_t index) {
    require(index < context.size(), "out of scope typed slot");
    return context[index];
}

void charge_domain(const SchemaNode& n, std::size_t& remaining, std::size_t depth);
SchemaNode open_domain(const SchemaNode& n, const std::vector<SchemaNode>& parameters, std::size_t scope,
                       std::size_t& remaining, std::size_t depth);
SchemaNode open_domain(const SchemaNode& n, const std::vector<SchemaNode>& parameters, std::size_t scope);
// The typing judgment of a proposition. Binders it opens leave the context.
void check_proposition(const SchemaNode& p, std::vector<SchemaNode>& context);
} // namespace cppl::artifact::detail
