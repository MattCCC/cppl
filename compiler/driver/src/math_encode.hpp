#pragma once
#include "cppl/artifact/evidence.hpp"
#include "math_elaboration.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"

#include <cstddef>
#include <map>
#include <string>
#include <vector>

namespace cppl::driver::math {
// The definitions one Law statement uses, shared by every scope of its encoder.
struct EncodeHelpers {
    TypedLaws& unit;
    std::map<std::string, std::size_t> slots{};
    artifact::SchemaNode declarations{"definitions"};
    std::size_t depth{};
    std::size_t instances{};
};

// SPEC: SCHEMA-030, SCHEMA-076. The member and index notation of a
// mathematical collection, `e[i]`, `e[i, j]`, `e.size()`, `e.contains(x)` and
// `e.at(i)`, as the functional observation it denotes. Both spellings then
// take one path through checking and encoding.
[[nodiscard]] Node collection_notation(const Node& n);

// SPEC: SCHEMA-001 to SCHEMA-005, SCHEMA-009 to SCHEMA-011, SCHEMA-030.
// Translates a checked source node into typed slots. Names never reach the
// statement: a binder is its position in the telescope.
struct Encode {
    EncodeHelpers* helpers{};
    detail::Scope names;
    std::map<std::string, std::size_t> slots;
    const std::map<std::string, const Node*>* structures{};
    std::map<std::string, const Node*> dictionaries;
    std::map<std::string, std::size_t> witnesses;
    std::map<std::string, std::size_t> cases;
    // The encoded proposition each lexical witness name establishes, for a
    // read written without its witness (SCHEMA-076).
    std::map<std::string, artifact::SchemaNode> facts;
    // SCHEMA-076. The enclosing guards, outermost first: the antecedent of
    // `==>`, the left operand of `&&`, the negated left operand of `||` and
    // the condition of `?:` (negated in its second arm).
    std::vector<artifact::SchemaNode> guards;
    // The type of each slot `bind` introduced, for value conversions (D9).
    std::map<std::size_t, artifact::SchemaNode> slot_types;
    std::map<std::string, std::size_t> parameters;
    std::map<std::string, std::vector<std::string>> families;

    std::size_t index(const Node& n) const;
    static std::size_t number(const Node& n);
    static std::size_t numeral(const Node& n);
    artifact::SchemaNode argument(const Node& n, const std::string& kind);
    Encode closed_scope() const;
    artifact::SchemaNode telescope(const Node& params);
    artifact::SchemaNode type(const Node& n);
    artifact::SchemaNode bind(const Node& binder);
    artifact::SchemaNode definition(const Node& n);
    artifact::SchemaNode implicit_witness(const artifact::SchemaNode& collection, const artifact::SchemaNode& key,
                                          const Node& n) const;
    artifact::SchemaNode guarded(const Node& n, artifact::SchemaNode guard);
    artifact::SchemaNode type_of(const artifact::SchemaNode& value) const;
    artifact::SchemaNode conversion(const Node& n);
    artifact::SchemaNode expr(const Node& n);
};
} // namespace cppl::driver::math
