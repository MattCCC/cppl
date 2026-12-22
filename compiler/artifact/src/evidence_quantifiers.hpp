#pragma once

#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proposition.hpp"

#include <cstddef>
#include <cstdint>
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
enum class Projection : std::uint8_t { None, Finite, Unit, Components, Unpack, Supply, Branches, Combined, Focus };
struct QuantifierPlan {
    Projection mode{};
    SchemaNode supplied{};
};
QuantifierPlan unwrap_projection(SchemaNode& edge, bool structural);
struct Sequent {
    std::vector<SchemaNode> context, guards, hypotheses;
    SchemaNode body;
};
struct ObligationBody {
    kernel::Proposition formula;
    std::size_t atoms{};
};
struct SequentMode {
    bool numeric, mixed, decisions, product, split, congruent;
};
ObligationBody checked_leaf(Sequent leaf, std::size_t original, SequentMode mode);
ObligationBody reconstruct(Sequent input, std::size_t original, SequentMode mode, const QuantifierPlan& plan);

} // namespace cppl::artifact::detail
