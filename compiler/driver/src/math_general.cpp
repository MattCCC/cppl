// SPEC: SCHEMA-001, SCHEMA-066, SCHEMA-068, SCHEMA-069
#include "math_elaboration.hpp"
#include "math_schema.hpp"

#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::math::detail {
namespace {
bool graph_sort(const Type& type) {
    return type.kind == Kind::Rigid || type.kind == Kind::Integer || type.kind == Kind::Natural ||
           type.kind == Kind::Boolean;
}
} // namespace

std::string Elaborator::general(const Node& law) {
    check(law.form == Form::Schema && law.parts.size() == 3, law, "expected a mathematical Law");
    reserve(law);
    Scope scope;
    std::vector<std::string> parameters, domains, hypotheses;
    bool has_value = false;
    const Node no_arguments{Form::List, "", law.line};
    std::size_t next = 0;
    for (const auto& binder : law[0].parts) {
        check(binder.text != law.text, binder, "binder shadows Law name");
        check(binder[0].text != "@Pi", binder, "dependent function requires a general proof");
        if (dependent_binder(binder, scope, parameters, domains, no_arguments, next)) {
            has_value = true;
            continue;
        }
        auto type = resolve(binder[0], scope);
        if (type.kind == Kind::Universe) {
            check(!has_value && type.level == 0, binder, "expected an initial level-zero type parameter");
            // Nominal identity is local to this declaration. No arithmetic
            // operation on the representation of a rigid sort is available.
            auto sort = std::make_shared<Type>(Type{Kind::Rigid, binder.text});
            bind_name(scope, binder, std::make_shared<Value>(Value{type, {}, nullptr, {}, std::move(sort)}));
            universal_ = true;
        } else if (type.kind == Kind::Function) {
            check(type.parts.size() == 2 && graph_sort(type.parts[0]) && graph_sort(type.parts[1]), binder,
                  "unsupported general function signature");
            type.kind = Kind::Graph;
            const auto id = fresh();
            parameters.push_back(type.carrier() + " " + id);
            bind_name(scope, binder, term(std::move(type), id));
            universal_ = true;
        } else {
            check(type.dynamic(), binder, "unsupported universal parameter");
            introduce(binder, type, scope, parameters, domains);
            has_value = true;
        }
    }
    check(observations_.empty(), law, "function observation in binder domain");
    for (const auto& premise : law[1].parts) {
        auto p = require_type(evaluate(premise[0], scope), {Kind::Proposition}, premise);
        if (!premise.text.empty())
            bind_name(scope, premise, term({Kind::Evidence}, p->text));
        hypotheses.push_back("(" + p->text + ")");
    }
    const auto conclusion = require_type(evaluate(law[2], scope), {Kind::Proposition}, law[2]);
    domains.insert(domains.end(), observations_.begin(), observations_.end());
    domains.insert(domains.end(), hypotheses.begin(), hypotheses.end());
    std::string output = "law " + law.text + "(" + combine(parameters, ", ") + ")";
    if (!domains.empty())
        output += " expects (" + combine(domains, " && ") + ")";
    return output + " proves (" + conclusion->text + ");";
}
} // namespace cppl::driver::math::detail

namespace cppl::driver::math {
std::string general_law(const Node& law) {
    return detail::Elaborator{}.general(law);
}
} // namespace cppl::driver::math
