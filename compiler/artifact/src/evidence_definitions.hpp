#pragma once

#include "cppl/artifact/evidence.hpp"

#include <cstddef>
#include <set>
#include <vector>

namespace cppl::artifact::detail {
using Telescope = std::vector<SchemaNode>;

void check_type(const SchemaNode& t, const Telescope& context, bool binder);
SchemaNode infer_type(const SchemaNode& term, const Telescope& context);
SchemaNode choice_type(const SchemaNode& choice, const Telescope& context);
SchemaNode constructor_type(const SchemaNode& term, const Telescope& context);
SchemaNode match_type(const SchemaNode& term, const Telescope& context);
SchemaNode apply_definition(const SchemaNode& definition, const SchemaNode& call, const Telescope& context);

class TypedDefinitions {
    std::vector<SchemaNode> checked_;
    std::set<std::size_t> used_;
    std::size_t budget_{4096};
    void charge(const SchemaNode& n, std::size_t depth);
    void eliminate(SchemaNode& term, const Telescope& context);

  public:
    void read(SchemaNode& declarations);
    void expand(SchemaNode& term, const Telescope& context);
    void finish() const;
};
} // namespace cppl::artifact::detail
