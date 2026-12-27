// SPEC: SCHEMA-001, SCHEMA-066, SCHEMA-068, SCHEMA-069
#include "math_elaboration.hpp"
#include "math_schema.hpp"

#include <cstddef>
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

void Elaborator::general_value(const Node& binder, Type type, Scope& scope, std::vector<std::string>& parameters,
                               std::vector<std::string>& domains) {
    if (type.kind == Kind::Function) {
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
    }
}

void Elaborator::general_parameters(const Node& decl, Scope& scope, std::vector<std::string>& parameters,
                                    std::vector<std::string>& domains) {
    next_ = 0;
    observed_.clear();
    observations_.clear();
    universal_ = false;
    bool has_value = false;
    const Node no_arguments{Form::List, "", decl.line};
    std::size_t next = 0;
    for (const auto& binder : decl[0].parts) {
        check(binder.text != decl.text, binder, "binder shadows Law name");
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
        } else if (type.kind == Kind::Dictionary) {
            const auto& structure = *declarations_.at(type.name);
            used_.insert(type.name);
            Scope types, fields;
            bind_name(types, structure[0],
                      std::make_shared<Value>(
                          Value{{Kind::Universe}, {}, nullptr, {}, std::make_shared<Type>(type.parts[0])}));
            for (std::size_t i = 1; i < structure.parts.size(); ++i) {
                const auto& field = structure[i];
                general_value(field, resolve(field[0], types), fields, parameters, domains);
            }
            bind_name(scope, binder, std::make_shared<Value>(Value{std::move(type), {}, nullptr, std::move(fields)}));
            has_value = true;
        } else {
            general_value(binder, std::move(type), scope, parameters, domains);
            has_value = true;
        }
    }
    check(observations_.empty(), decl, "function observation in binder domain");
}

// A use at a concrete carrier cannot justify ill-typed arithmetic at an
// abstract sort. Check the body over its own telescope before substitution.
void Elaborator::check_definition(const Node& decl) {
    Scope scope;
    std::vector<std::string> parameters, domains;
    general_parameters(decl, scope, parameters, domains);
    const auto type = resolve(decl[1], scope);
    check(type.dynamic() || type.kind == Kind::Proposition, decl, "unsupported definition result");
    require_type(evaluate(decl[2], scope), type, decl);
}

std::string Elaborator::general(const Node& law) {
    check(law.form == Form::Schema && law.parts.size() == 3, law, "expected a mathematical Law");
    reserve(law);
    Scope scope;
    std::vector<std::string> parameters, domains, hypotheses;
    general_parameters(law, scope, parameters, domains);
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
