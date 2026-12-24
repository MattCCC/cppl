#pragma once

#include "cppl/artifact/evidence.hpp"
#include "evidence_quantifiers.hpp"

#include <cstddef>
#include <map>
#include <optional>
#include <set>
#include <vector>

namespace cppl::artifact::detail {
using Telescope = std::vector<SchemaNode>;

bool ordinary(const SchemaNode& type);
SchemaNode product_goal(const Telescope& context, const Telescope& premises, const SchemaNode& goal,
                        const SchemaNode& edge);
SchemaNode specialized(const SchemaNode& expression, const Telescope& args);
SchemaNode value_level(const SchemaNode& t, const Telescope& context);
SchemaNode field_type(const SchemaNode& t, const SchemaNode& carrier);
void check_telescope(const SchemaNode& signature);
bool same_structure(const SchemaNode& a, const SchemaNode& b);
void check_structure(const SchemaNode& t, const Telescope& context);
void check_fiber(const SchemaNode& t, const SchemaNode& family, const Telescope& context);
void collection_observations(SchemaNode& formula, Telescope& context);
bool finite_bound(const SchemaNode& condition, const Telescope& context);
void check_type(const SchemaNode& t, const Telescope& context, bool binder);
// SCHEMA-031. The type that a quantifier binds, which is always ordinary.
void check_quantified(const SchemaNode& t, const Telescope& context);
SchemaNode infer_type(const SchemaNode& n, const Telescope& context);
SchemaNode application_type(const SchemaNode& term, const SchemaNode& type, std::size_t offset,
                            const Telescope& context);
SchemaNode choice_type(const SchemaNode& choice, const Telescope& context);
SchemaNode decision_type(const SchemaNode& condition, const Telescope& context);
SchemaNode constructor_type(const SchemaNode& n, const Telescope& context);
SchemaNode match_type(const SchemaNode& n, const Telescope& context);
bool split_requested(const SchemaNode& edge, bool numeric);
void constructor_cases(const Telescope& context, Telescope& hypotheses, SchemaNode& goal);
SchemaNode apply_definition(const SchemaNode& definition, const SchemaNode& call, const Telescope& context);
// SCHEMA-088. The type of `(pair a b)`: the pair of the types of its parts.
SchemaNode pair_type(const SchemaNode& pair, const Telescope& context);
// Whether a quotient type or an opened quotient equality occurs in `n`.
bool mentions_quotient(const SchemaNode& n);
inline constexpr const char* kQuotientPlaces =
    "a quotient type is admitted only as the type of a Law or lift parameter, of a variable quantified in a Law's "
    "statement and of a definition result (SCHEMA-086)";

// Witnesses always refer to the current sequent. Case ordinals are
// disjoint from premise indices and live for exactly one arm.
struct Witnesses {
    std::map<std::size_t, SchemaNode> known;
    std::vector<SchemaNode> path;
    // SCHEMA-076. The guards of the enclosing `imp`, `and`, `or` and
    // `choice` operands, outermost first, each a node of the tree being
    // resolved or of the negation the enclosing frame holds.
    std::vector<const SchemaNode*> guards;
    std::size_t remaining{kNodes * 4};

    void charge(const SchemaNode& n, std::size_t depth);
    void resolve(SchemaNode& n, std::size_t depth = 0);
};

class TypedDefinitions {
    std::map<std::size_t, std::size_t> decisions_;
    void decision(SchemaNode& n, const Telescope& context, bool guard) const;
    bool multiplicity(SchemaNode& n, const Telescope& context);
    // RFC 0068, COLLTERM-004 to COLLTERM-012 (evidence_collection_terms_rules.cpp).
    void collection_terms(SchemaNode& n, const Telescope& context);
    std::vector<SchemaNode> checked_;
    std::set<std::size_t> used_;
    std::size_t budget_{4096};
    void charge(const SchemaNode& n, std::size_t depth);
    void eliminate(SchemaNode& n, const Telescope& context);
    // SCHEMA-086, SCHEMA-087 (RFC 0064). The carrier of each quotient by its
    // slot, and each definition over a quotient as it was declared.
    std::map<std::size_t, SchemaNode> quotients_;
    std::map<std::size_t, SchemaNode> declared_;
    void read_quotient(SchemaNode& d);
    SchemaNode carrier(const SchemaNode& type);
    std::optional<std::size_t> quotient_of(const SchemaNode& term, const Telescope& types) const;
    void bind(SchemaNode& type, Telescope& types);
    void mark(SchemaNode& n, Telescope& types, std::set<std::size_t>& lifts);
    SchemaNode relation(std::size_t quotient, const SchemaNode& a, const SchemaNode& b, const Telescope& context);
    SchemaNode opened(const SchemaNode& statement);
    void require_claims(std::size_t lift, const SchemaNode& law, const std::vector<SchemaClaim>& prefix);

  public:
    void read(SchemaNode& declarations);
    // SCHEMA-086 to SCHEMA-088. Reads a Law over quotients as a Law over
    // their carriers before anything else reads it (QR6). `computed` holds the
    // places of the propositions that a writer names as read already
    // (SchemaReading), and is empty for a certificate.
    void open(SchemaNode& law, const std::vector<SchemaClaim>& prefix, const std::set<std::size_t>& computed);
    void reflection(const SchemaNode& premise, const Telescope& context);
    void expand(SchemaNode& n, const Telescope& context);
    void finish() const;
};
} // namespace cppl::artifact::detail
