// SPEC: SCHEMA-007. Distinct nominal types share the natural carrier
// only after specialization. No constructor can be introduced by a cast.
#include "math_elaboration.hpp"
#include "math_schema.hpp"

#include <algorithm>
#include <cstddef>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::math::detail {
namespace {
std::size_t tag(const Node& parent, const Node& pattern) {
    const auto it = std::find_if(parent.parts.begin(), parent.parts.end(),
                                 [&](const Node& constructor) { return constructor.text == pattern.text; });
    check(it != parent.parts.end(), pattern, "constructor does not belong to " + parent.text);
    return static_cast<std::size_t>(it - parent.parts.begin());
}
Type nominal(const Node& parent) {
    return {parent.parts.back().parts.empty() ? Kind::Finite : Kind::Chain, parent.text};
}
} // namespace

Ptr Elaborator::construct(const Node& node, const Node& parent, const Scope& scope) {
    const auto index = tag(parent, node);
    used_.insert(parent.text);
    const auto type = nominal(parent);
    if (parent[index].parts.empty()) {
        check(node.form == Form::Name, node, "nullary constructor takes no arguments");
        return term(type, "@N(" + std::to_string(index) + ")");
    }
    check(node.form == Form::Apply && node[0].parts.size() == 1, node, "successor needs one field");
    auto child = require_type(evaluate(node[0][0], scope), type, node);
    return term(type, "(" + child->text + " + @N(1))");
}
Ptr Elaborator::match_value(const Node& node, const Scope& scope) {
    const auto scrutinee = evaluate(node[0], scope);
    const auto& type = scrutinee->type;
    check(type.kind == Kind::Finite || type.kind == Kind::Chain, node, "match requires an inductive value");
    const auto& parent = *declarations_.at(type.name);
    check(node.parts.size() == parent.parts.size() + 1, node, "incomplete or excess match arms");
    std::vector<Ptr> branches(parent.parts.size());
    for (std::size_t i = 1; i < node.parts.size(); ++i) {
        const auto& arm = node[i];
        const auto index = tag(parent, arm);
        check(!branches[index], arm, "duplicate match arm");
        check(arm.parts.size() == parent[index].parts.size() + 1, arm, "pattern arity mismatch");
        auto local = scope;
        if (!parent[index].parts.empty()) {
            // This branch is reached only for a strictly positive tag.
            bind_name(local, arm[0], term(type, "(" + scrutinee->text + " - @N(1))"));
        }
        auto value = evaluate(arm.parts.back(), local);
        check(value->type.dynamic(), arm, "match must return a value");
        branches[index] = std::move(value);
    }
    auto result = branches.back();
    for (std::size_t i = branches.size() - 1; i > 0; --i) {
        const auto& branch = branches[i - 1];
        check(branch->type == result->type, node, "inconsistent match arm types");
        result = term(branch->type, "((" + scrutinee->text + " == @N(" + std::to_string(i - 1) + ")) ? " +
                                        branch->text + " : " + result->text + ")");
    }
    return result;
}
} // namespace cppl::driver::math::detail
