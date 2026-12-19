#include "cppl/analysis/analyze.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/elaboration/elaborate.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/json/json.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/storage.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "decode.hpp"
#include "wire.hpp"

#include <bit>
#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::interchange {
namespace {
using detail::require;
using json::Array;
using json::Object;
using json::Value;

std::string scalar(const vir::Type& type) {
    require(!type.is_refined() && !type.representation.is_known(), "unsupported C++L refinement or representation");
    if (type.is_boolean())
        return "bool";
    require(type.is_integer(), "expected a scalar integer");
    const auto integer = type.integer_type();
    if (type.is_domain())
        return integer.is_signed ? "Z" : "N";
    return std::string(integer.is_signed ? "i" : "u") + std::to_string(integer.width);
}

// A projection of the existing elaborator's typed values. A new VIR node
// needs an explicit representation here before it can cross the boundary.
struct Encoder {
    std::vector<std::string> scope;
    std::size_t nodes = 0;

    Value signature(const std::vector<vir::Parameter>& parameters) {
        scope.clear();
        Array params;
        for (const auto& parameter : parameters) {
            require(parameter.passing == source::ParameterPassing::Value, "only value parameters are portable");
            scope.push_back(parameter.name);
            params.emplace_back(Array{parameter.name, scalar(parameter.type)});
        }
        return params;
    }

    Value term(const vir::Expr& expr, std::size_t depth = 0) {
        require(depth < 32 && ++nodes <= 2048, "C++L export budget exhausted");
        if (!expr.type.is_proposition())
            static_cast<void>(scalar(expr.type));
        if (const auto* ref = std::get_if<vir::ParameterRef>(&expr.node)) {
            require(ref->parameter < scope.size(), "invalid elaborated binder");
            return scope.at(ref->parameter);
        }
        if (const auto* literal = std::get_if<vir::IntLiteral>(&expr.node)) {
            const bool wide = expr.type == vir::Type::integer(64, false);
            return Array{"literal", scalar(expr.type),
                         wide ? std::to_string(std::bit_cast<std::uint64_t>(literal->value))
                              : std::to_string(literal->value)};
        }
        const auto operation = [&](const std::string& op, const std::vector<vir::Expr>& operands) {
            Array items{op};
            for (const auto& operand : operands)
                items.push_back(term(operand, depth + 1));
            return items;
        };
        if (const auto* binary = std::get_if<vir::Binary>(&expr.node))
            return operation(detail::binary_name(binary->op), binary->operands);
        if (const auto* conditional = std::get_if<vir::Conditional>(&expr.node))
            return operation("if", conditional->operands);
        if (const auto* negation = std::get_if<vir::Negation>(&expr.node))
            return operation("not", negation->operands);
        if (const auto* minus = std::get_if<vir::Minus>(&expr.node))
            return operation("neg", minus->operands);
        if (const auto* implication = std::get_if<vir::Implication>(&expr.node))
            return operation("implies", implication->operands);
        if (const auto* connective = std::get_if<vir::Connective>(&expr.node)) {
            using Kind = vir::Connective::Kind;
            switch (connective->kind) {
                case Kind::Conjunction:
                    return operation("all", connective->operands);
                case Kind::Disjunction:
                    return operation("any", connective->operands);
                case Kind::Equivalence:
                    return operation("iff", connective->operands);
            }
        }
        if (const auto* conversion = std::get_if<vir::Conversion>(&expr.node)) {
            require(!conversion->stored && !conversion->enumerated && conversion->operands.size() == 1,
                    "conversion carries additional obligations");
            return Array{"convert", scalar(expr.type), term(conversion->operands.front(), depth + 1)};
        }
        const auto quantified = [&](const std::string& op, const auto& quantifier) {
            const auto saved = scope.size();
            Array binders;
            for (const auto& binder : quantifier.binders) {
                scope.push_back("_bound" + std::to_string(scope.size()));
                binders.emplace_back(Array{scope.back(), scalar(binder)});
            }
            require(quantifier.body.size() == 1, "invalid elaborated quantifier");
            auto body = term(quantifier.body.front(), depth + 1);
            scope.resize(saved);
            return Array{op, std::move(binders), std::move(body)};
        };
        if (const auto* universal = std::get_if<vir::Universal>(&expr.node))
            return quantified("forall", *universal);
        if (const auto* some = std::get_if<vir::Existential>(&expr.node))
            return quantified("exists", *some);
        throw json::Error("C++L expression outside the portable profile");
    }

    Value law(const vir::Law& law) {
        require(law.dependent_parameters.empty(), "dependent signatures are not portable");
        auto params = signature(law.parameters);
        return Object{{"kind", law.trusted ? "assumption" : "law"},
                      {"name", law.name},
                      {"params", params},
                      {"at", location(law.range.begin)},
                      {"requires", law.premise ? term(*law.premise) : Value{}},
                      {"claim", term(law.proposition)},
                      {"by", nullptr}};
    }

    Value function(const vir::Function& fn, const std::string& file) {
        if (!fn.contract || !fn.returned_value)
            throw json::Error("a portable function requires a contract and a body");
        require(!fn.definition && !fn.defined_elsewhere && !fn.dispatch && !fn.constructed &&
                    fn.redeclared_contracts.empty() && fn.object_premises.empty() &&
                    fn.contract->capabilities.empty() && fn.contract->measures.empty() && fn.library_models.empty(),
                "unsupported function boundary, storage effect or measure");
        auto params = signature(fn.parameters);
        Array preconditions;
        for (const auto& precondition : fn.contract->preconditions)
            preconditions.push_back(term(precondition));
        auto body = term(*fn.returned_value);
        scope.emplace_back("result");
        auto where = fn.range.begin;
        where.file = file;
        return Object{{"kind", "function"},
                      {"name", fn.qualified_name},
                      {"params", params},
                      {"at", location(where)},
                      {"returns", scalar(fn.result)},
                      {"requires", preconditions},
                      {"ensures", term(fn.contract->postcondition)},
                      {"body", body}};
    }
};

enum class Projection : std::uint8_t { Scalar, Archive };

vir::Module elaborate_source(const std::string& code, const std::string& file, Projection profile) {
    diagnostics::Engine engine;
    auto stream = frontend::lex(code, file);
    const auto syntax = frontend::recognize(stream, engine);
    require(!engine.has_errors(), "invalid C++L source");
    if (profile == Projection::Scalar)
        require(syntax.proofs.empty() && syntax.pure_markers.empty() && syntax.loops.empty() &&
                    syntax.path_contradictions.empty() && syntax.path_splits.empty() &&
                    syntax.refinement_types.empty() && syntax.unsafe_blocks.empty() &&
                    syntax.unsafe_functions.empty() && syntax.validations.empty() && syntax.unchecked_clauses.empty() &&
                    syntax.ghost_declarations.empty() && syntax.namespaces.empty() &&
                    syntax.explicit_instantiations.empty() && syntax.template_definitions.empty(),
                "expected standalone scalar C++L laws or verified functions");
    clangbridge::ParseRequest request;
    request.path = "portable.cpp";
    request.arguments = {"-x", "c++", "-std=c++20", "-nostdinc"};
    frontend::ProjectionOptions projection;
    projection.unit_key = "portable";
    const auto analyzed = analysis::analyze(stream, syntax, projection, std::move(request));
    require(analyzed && !analyzed->unit.has_errors, "Clang rejected the C++L projection");
    auto elaborated = elaboration::elaborate({syntax, analyzed->projection, analyzed->unit, 202002}, engine);
    const auto& module = elaborated.module;
    require(!engine.has_errors(), "C++L elaboration failed");
    if (profile == Projection::Scalar)
        require(module.memory_assumptions.empty() && module.proofs.empty() &&
                    module.laws.size() == syntax.laws.size() &&
                    module.functions.size() == syntax.verified_functions.size(),
                "C++L elaboration failed or omitted a declaration");
    return std::move(elaborated.module);
}

} // namespace

vir::Module archive_module(const std::string& code, const std::string& file) {
    return elaborate_source(code, file, Projection::Archive);
}

json::Value cppl_module(const std::string& code, const std::string& file, const std::string& name) {
    const auto module = elaborate_source(code, file, Projection::Scalar);
    Encoder encoder;
    Array entries;
    for (const auto& law : module.laws)
        entries.push_back(encoder.law(law));
    for (const auto& fn : module.functions)
        entries.push_back(encoder.function(fn, file));
    return Object{
        {"format", "cppl-vir-1"},
        {"module", name},
        {"frontend", "cppl"},
        {"semantics", semantics()},
        {"capabilities", Array{"math", "machine", "laws", "branches", "contracts", "quantifiers", "assumptions"}},
        {"unsupported", Array{"memory", "calls", "exceptions", "floating"}},
        {"types", Object{}},
        {"imports", Object{}},
        {"declarations", std::move(entries)}};
}

} // namespace cppl::interchange
