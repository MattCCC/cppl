#pragma once

#include "cppl/artifact/evidence.hpp"
#include "evidence_quantifiers.hpp"

#include <cstddef>
#include <map>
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
    void decision(SchemaNode& n, const Telescope& context) const;
    bool multiplicity(SchemaNode& n, const Telescope& context);
    std::vector<SchemaNode> checked_;
    std::set<std::size_t> used_;
    std::size_t budget_{4096};
    void charge(const SchemaNode& n, std::size_t depth);
    void eliminate(SchemaNode& n, const Telescope& context);

  public:
    void read(SchemaNode& declarations);
    void reflection(const SchemaNode& premise, const Telescope& context);
    void expand(SchemaNode& n, const Telescope& context);
    void finish() const;
};
} // namespace cppl::artifact::detail
