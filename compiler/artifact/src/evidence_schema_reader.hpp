#pragma once
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proposition.hpp"
#include "evidence_quantifiers.hpp"

#include <cstddef>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::artifact::detail {
inline constexpr std::size_t kDepth = 32;

// Only collect pointers to the immutable, scoped source assumptions.
// A successful search returns the actual propositions to prove.
class Relations {
    struct Step {
        std::string to;
        const SchemaNode* equation;
    };
    std::map<std::string, std::vector<Step>> edges_;
    std::vector<const SchemaNode*> memberships_;
    std::vector<const SchemaNode*> predicates_;
    std::vector<const SchemaNode*> decisions_;
    std::vector<const SchemaNode*> universals_;
    std::size_t fuel_{kNodes * 16};
    void charge();

  public:
    void collect(const SchemaNode& premise);
    std::optional<SchemaNode> path(const SchemaNode& from, const SchemaNode& to);
    std::optional<SchemaNode> extensional(const SchemaNode& a, const SchemaNode& b,
                                          const std::vector<SchemaNode>& context);
    std::optional<SchemaNode> membership(const SchemaNode& target);
    std::optional<SchemaNode> predicate(const SchemaNode& target);
    std::optional<SchemaNode> decision(const SchemaNode& disjunction);
    std::optional<SchemaNode> reflection(const SchemaNode& guard);
    // The universal premises in force, as collected.
    const std::vector<const SchemaNode*>& universals() const {
        return universals_;
    }
};

bool identifier(const SchemaNode& n);
std::string_view model_domain(std::string_view operation);
SchemaNode read_schema(std::string_view certificate);
void check_nominals(const SchemaNode& law);
void check_inductive(const SchemaNode& type);
kernel::Proposition scalar_goal(const SchemaNode& law, const std::vector<SchemaClaim>& prefix);
kernel::Proposition observed_goal(const std::vector<SchemaNode>& context, const std::vector<SchemaNode>& guards,
                                  const std::vector<SchemaNode>& hypotheses, const SchemaNode& body, bool mixed,
                                  bool congruent);
void complete_group(const std::vector<SchemaClaim>& prefix, const SchemaNode* next);
} // namespace cppl::artifact::detail
