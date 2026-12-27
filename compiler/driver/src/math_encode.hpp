#pragma once
#include "cppl/artifact/evidence.hpp"
#include "math_elaboration.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"

#include <cstddef>
#include <map>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::math {
// The definitions one Law statement uses, shared by every scope of its encoder.
struct EncodeHelpers {
    TypedLaws& unit;
    std::map<std::string, std::size_t> slots{};
    artifact::SchemaNode declarations{"definitions"};
    std::size_t depth{};
    std::size_t instances{};
    // Whether the sequent is stated over carriers, with every definition of
    // its propositions unfolded.
    bool carriers{};
};

// math_carriers.cpp, SCHEMA-077, SCHEMA-086. States an encoded sequent over
// the carriers of its quotients where a proposition that only evidence states
// observes a quotient value, and leaves any other sequent as it is.
void state_over_carriers(const Sequent& sequent, Encode& encoder, artifact::SchemaNode& context,
                         artifact::SchemaNode& given, artifact::SchemaNode& goal);
// Adds the definitions that were encoded for a statement as its last part. The
// reader refuses one that is not used, so a statement over carriers keeps and
// numbers those that it and the `terms` read with it still name.
void add_definitions(artifact::SchemaNode& statement, EncodeHelpers& helpers,
                     std::span<artifact::SchemaNode> terms = {});

// SCHEMA-076. The guard where a proposition fails, without a double negation.
[[nodiscard]] artifact::SchemaNode negated(const artifact::SchemaNode& p);

// SCHEMA-007. `true` and `false` where a `bool` value is expected are the
// decisions of `top` and `bottom`, as the reader's Boolean split writes them.
[[nodiscard]] artifact::SchemaNode boolean_term(artifact::SchemaNode value, const artifact::SchemaNode& type);

// SPEC: SCHEMA-085. A collection construction (`concat`, `update`,
// `reverse`, `transform`, `slice`, `insert`, `erase`, `filter`, `keys`, `put`,
// `set_union`, `set_intersection`, `set_difference`): an encoder node that
// is observed away and never reaches a statement.
[[nodiscard]] bool construction(const artifact::SchemaNode& n);
// The name of a collection construction, for the typed-unit classifier.
[[nodiscard]] bool construction_name(std::string_view name);
// A read of a construction occurs somewhere in `n`.
[[nodiscard]] bool reads_construction(const artifact::SchemaNode& n);

// SPEC: COLLECTION-002. `{}` where its context has the collection type
// `type` is the empty literal of that type; every other value, and `{}`
// under a type that is no collection type, is itself.
[[nodiscard]] artifact::SchemaNode empty_of(artifact::SchemaNode value, const artifact::SchemaNode& type);
// Refuses `{}` that no context gave a type.
void typed_literal(const artifact::SchemaNode& n, const Node& at);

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
    // The type of each slot `bind` introduced, for value conversions.
    std::map<std::size_t, artifact::SchemaNode> slot_types;
    std::map<std::string, std::size_t> parameters;
    std::map<std::string, std::vector<std::string>> families;
    // SCHEMA-077, SCHEMA-087. Whether a quotient value is its carrier value
    // here: in the body of a definition and in evidence, as the reader reads
    // both, and in no statement.
    bool representatives{};

    // The type that a value declared of `type` has in this scope.
    artifact::SchemaNode seen(const artifact::SchemaNode& type) const;
    // SCHEMA-077. A term of evidence. Evidence follows the statement it is
    // for, so this scope reads no proposition of the source after it.
    artifact::SchemaNode evidence_term(const Node& n);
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
    artifact::SchemaNode guarded(const Node& n, artifact::SchemaNode guard, const artifact::SchemaNode& expected = {});
    artifact::SchemaNode type_of(const artifact::SchemaNode& value) const;
    artifact::SchemaNode conversion(const Node& n);
    artifact::SchemaNode expr(const Node& n);
    // A term in a position that observes a construction (SCHEMA-085).
    artifact::SchemaNode operand(const Node& n);
    artifact::SchemaNode encoded(const Node& n);

    // COLLECTION-004, RFC 0068 (math_collection_values.cpp). A value where
    // the type `expected` is known, an empty node where it is not: `{}` is
    // the empty collection of that type, and a construction that nothing
    // observes there is the collection term it denotes.
    artifact::SchemaNode expr(const Node& n, const artifact::SchemaNode& expected);
    artifact::SchemaNode collection_value(const artifact::SchemaNode& value, const Node& n) const;
    artifact::SchemaNode segment_read(const artifact::SchemaNode& value, const artifact::SchemaNode& at,
                                      std::size_t guard, const Node& n) const;

    // SCHEMA-085 (math_constructions.cpp).
    std::optional<artifact::SchemaNode> function(const artifact::SchemaNode& f) const;
    artifact::SchemaNode construct(const Node& n);
    artifact::SchemaNode literal_value(const Node& n);
    artifact::SchemaNode construction_type(const artifact::SchemaNode& value) const;
    artifact::SchemaNode size_of(const artifact::SchemaNode& collection, const Node& n, bool as_written = false) const;
    artifact::SchemaNode membership(const artifact::SchemaNode& collection, const artifact::SchemaNode& key,
                                    std::size_t from, std::size_t depth, const Node& n) const;
    std::optional<artifact::SchemaNode> witnessed(const artifact::SchemaNode& p) const;
    artifact::SchemaNode bound_of(const artifact::SchemaNode& collection, const artifact::SchemaNode& key,
                                  const Node& n, bool as_written = false) const;
    void in_scope(const artifact::SchemaNode& witness, std::size_t base, const Node& n) const;
    artifact::SchemaNode lift(artifact::SchemaNode p, std::size_t base, const Node& n, bool segments = false) const;
    // COLLECTION-001. Reads whose collection or index reads a construction.
    artifact::SchemaNode read_bound(const artifact::SchemaNode& collection, const artifact::SchemaNode& key,
                                    std::size_t depth, const Node& n, bool as_written = false) const;
    std::optional<artifact::SchemaNode> stated(const artifact::SchemaNode& collection, const artifact::SchemaNode& key,
                                               const Node* name, const Node& n, bool as_written) const;
    artifact::SchemaNode dependent_read(artifact::SchemaNode value, const Node& n) const;
    void resolve_reads(artifact::SchemaNode& t, std::size_t next, std::size_t limit,
                       std::vector<artifact::SchemaNode>& bounds, const Node& n) const;
    artifact::SchemaNode extensional(const artifact::SchemaNode& a, const artifact::SchemaNode& b, const Node& n) const;
    artifact::SchemaNode equality(artifact::SchemaNode a, artifact::SchemaNode b, const Node& n) const;
    artifact::SchemaNode settled(artifact::SchemaNode value, const Node& n) const;
};
} // namespace cppl::driver::math
