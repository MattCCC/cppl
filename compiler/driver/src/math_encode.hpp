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
    artifact::SchemaNode expr(const Node& n);
};
} // namespace cppl::driver::math
