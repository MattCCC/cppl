// The proposition `let h = e;` binds: the one `e` establishes at its
// arguments, computed from the evidence and nothing else (SPEC.md PROOF-018).

#include "cppl/clang/ast.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/elaboration/elaborate.hpp"
#include "cppl/elaboration/index_references.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/references.hpp"
#include "cppl/vir/types.hpp"
#include "elaborate_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::elaboration::detail::elaborator {

namespace {

constexpr unsigned kMaxDepth = 256;

// Restates every position `expression` holds: `position` maps one written in a
// type, `reference` a parameter reference, which it may replace by a term. Only
// the nodes a proposition over values is made of are followed; any other is not
// restated, and the whole statement is refused rather than read in part.
template <class Position, class Reference>
bool restated(vir::Expr& expression, const Position& position, const Reference& reference, unsigned depth) {
    if (depth > kMaxDepth)
        return false;
    if (!visit_index_references(expression, [&](std::uint32_t& at, std::size_t) { return position(at); }))
        return false;
    if (std::holds_alternative<vir::ParameterRef>(expression.node))
        return reference(expression);
    return std::visit(
        [&](auto& node) {
            using Node = std::decay_t<decltype(node)>;
            constexpr bool proposition =
                std::is_same_v<Node, vir::IntLiteral> || std::is_same_v<Node, vir::Floating> ||
                std::is_same_v<Node, vir::Call> || std::is_same_v<Node, vir::Binary> ||
                std::is_same_v<Node, vir::Negation> || std::is_same_v<Node, vir::Minus> ||
                std::is_same_v<Node, vir::Conversion> || std::is_same_v<Node, vir::Conditional> ||
                std::is_same_v<Node, vir::Projection> || std::is_same_v<Node, vir::Element> ||
                std::is_same_v<Node, vir::Aggregate> || std::is_same_v<Node, vir::FormalEquality> ||
                std::is_same_v<Node, vir::Universal> || std::is_same_v<Node, vir::Existential> ||
                std::is_same_v<Node, vir::Implication> || std::is_same_v<Node, vir::Connective> ||
                std::is_same_v<Node, vir::ElementBound>;
            if constexpr (!proposition) {
                return false;
            } else {
                bool kept = true;
                const auto children = [&](std::vector<vir::Expr>& nodes) {
                    for (vir::Expr& child : nodes)
                        kept = kept && restated(child, position, reference, depth + 1);
                };
                if constexpr (requires { node.operands; })
                    children(node.operands);
                if constexpr (requires { node.arguments; })
                    children(node.arguments);
                if constexpr (requires { node.body; })
                    children(node.body);
                if constexpr (requires { node.extent; })
                    children(node.extent);
                return kept;
            }
        },
        expression.node);
}

// A statement of the evidence's own parameters, read where `by` positions
// already stand in front of them.
bool moved_past(vir::Expr& expression, std::uint32_t by) {
    const auto position = [by](std::uint32_t& at) {
        if (at > std::numeric_limits<std::uint32_t>::max() - by)
            return false;
        at += by;
        return true;
    };
    return restated(
        expression, position,
        [&](vir::Expr& parameter) { return position(std::get<vir::ParameterRef>(parameter.node).parameter); }, 0);
}

bool type_moved_past(vir::Type& type, std::uint32_t by) {
    vir::Expr carrier;
    carrier.type = type;
    carrier.node = vir::IntLiteral{};
    if (!moved_past(carrier, by))
        return false;
    type = std::move(carrier.type);
    return true;
}

// The binder standing at `level` is instantiated at `value`: a reference to it
// becomes `value`, and each binder after it moves in by one. `value` is stated
// where the binder's quantifier stands, so nothing in it moves. A type that
// names the binder can name only a binder in its place, never a term.
bool instantiated(vir::Expr& expression, std::uint32_t level, const vir::Expr& value) {
    const auto* named = std::get_if<vir::ParameterRef>(&value.node);
    const auto position = [&](std::uint32_t& at) {
        if (at == level) {
            if (named == nullptr)
                return false;
            at = named->parameter;
        } else if (at > level) {
            --at;
        }
        return true;
    };
    const auto reference = [&](vir::Expr& parameter) {
        std::uint32_t& at = std::get<vir::ParameterRef>(parameter.node).parameter;
        if (at == level)
            parameter = value;
        else if (at > level)
            at -= 1U;
        return true;
    };
    return restated(expression, position, reference, 0);
}

} // namespace

// SPEC: PROOF-018, INDUCT-005. A premise bound where the zero arms with the
// subjects `then` enclosed it, restated where those with the subjects `now`
// do; `opened` holds the subjects of every induction whose arms opened since.
// Every subject is a parameter position counted as though no induction had
// consumed one. False where the premise mentions a subject in `opened`, which
// is out of scope in its arms.
bool restated_since(vir::Expr& expression, const std::vector<std::uint32_t>& then,
                    const std::vector<std::uint32_t>& now, const std::vector<std::uint32_t>& opened) {
    std::vector<std::uint32_t> consumed = then;
    std::ranges::sort(consumed);
    const auto position = [&](std::uint32_t& at) {
        std::uint32_t original = at;
        for (const std::uint32_t subject : consumed)
            if (subject <= original)
                ++original;
        if (std::ranges::find(opened, original) != opened.end())
            return false;
        at = original - static_cast<std::uint32_t>(std::ranges::count_if(
                            now, [original](std::uint32_t subject) { return subject < original; }));
        return true;
    };
    return restated(
        expression, position,
        [&](vir::Expr& parameter) { return position(std::get<vir::ParameterRef>(parameter.node).parameter); }, 0);
}

// SPEC: INDUCT-005, PROOF-019. An alias or a value binding standing where an
// induction is written reads its subject when this holds of it.
bool mentions_position(const vir::Expr& expression, std::uint32_t position) {
    if (!visit_index_references(expression,
                                [position](std::uint32_t reference, std::size_t) { return reference != position; }))
        return true;
    if (const auto* parameter = std::get_if<vir::ParameterRef>(&expression.node))
        return parameter->parameter == position;
    return std::visit(
        [&](const auto& node) {
            const auto mentions = [&](const vir::Expr& child) {
                return mentions_position(child, position);
            };
            if constexpr (requires { node.operands; }) {
                return std::ranges::any_of(node.operands, mentions);
            } else if constexpr (requires { node.arguments; }) {
                return std::ranges::any_of(node.arguments, mentions);
            } else if constexpr (requires { node.body; }) {
                return std::ranges::any_of(node.body, mentions);
            } else {
                return false;
            }
        },
        expression.node);
}

// SPEC: PROOF-018. The statement the evidence makes at `arguments`, as `exact`
// instantiates it: first the evidence's own parameters, then each quantifier
// its statement leads with, through implications. A premise stated apart from
// the statement, as a Law's `expects` is, stands in front of it while a
// parameter it is stated of has no argument; once each has one, the premise is
// left out, to be established where the binding stands (PROOF-016).
std::optional<vir::Expr> evidence_statement(const CitedStatement& cited, std::uint32_t base,
                                            const std::vector<vir::Expr>& arguments, const vir::Reference& evidence,
                                            const source::SourceLocation& location, diagnostics::Engine& engine) {
    const auto unrestated = [&] {
        report(engine, diagnostics::Category::UnsupportedSemantics, location,
               "what '" + evidence.name + "' establishes at these arguments cannot be restated here",
               "state the proposition, as in 'let h : P = " + evidence.name + "(...);' (SPEC.md PROOF-018)");
        return std::nullopt;
    };

    // What a premise or a quantifier is put in front of may be a C++ condition,
    // of type `bool`; the statement they make of it is a proposition.
    vir::Expr stated = cited.statement;
    if (cited.premise.has_value()) {
        vir::Expr implication;
        implication.type = vir::Type::proposition();
        implication.provenance = stated.provenance;
        implication.node = vir::Implication{{*cited.premise, std::move(stated)}};
        stated = std::move(implication);
    }
    if (!cited.parameters.empty()) {
        vir::Universal quantified{cited.parameters, {}};
        for (vir::Type& binder : quantified.binders)
            if (!type_moved_past(binder, base))
                return unrestated();
        if (!moved_past(stated, base))
            return unrestated();
        quantified.body.push_back(std::move(stated));
        vir::Expr closed;
        closed.type = vir::Type::proposition();
        closed.provenance = quantified.body.front().provenance;
        closed.node = std::move(quantified);
        stated = std::move(closed);
    }

    for (const vir::Expr& argument : arguments) {
        vir::Expr* current = &stated;
        unsigned premises = 0;
        while (auto* implication = std::get_if<vir::Implication>(&current->node)) {
            if (implication->operands.size() != 2 || ++premises > 32)
                return unrestated();
            current = &implication->operands[1];
        }
        auto* quantified = std::get_if<vir::Universal>(&current->node);
        if (quantified == nullptr || quantified->binders.empty() || quantified->body.size() != 1) {
            report(engine, diagnostics::Category::ProofFailure, argument.provenance.range.begin,
                   vir::describe(evidence, cited.law_body) +
                       " is instantiated at more arguments than it quantifies over");
            return std::nullopt;
        }
        quantified->binders.erase(quantified->binders.begin());
        if (quantified->binders.empty()) {
            vir::Expr body = std::move(quantified->body.front());
            *current = std::move(body);
        }
        if (!instantiated(*current, base, argument))
            return unrestated();
    }

    if (cited.premise.has_value() && arguments.size() >= cited.parameters.size()) {
        auto* implication = std::get_if<vir::Implication>(&stated.node);
        if (implication == nullptr || implication->operands.size() != 2)
            return unrestated();
        vir::Expr conclusion = std::move(implication->operands[1]);
        stated = std::move(conclusion);
    }
    return stated;
}

// The statement a proof declaration or a Law makes of its own parameters
// (SPEC.md PROOF-018). A premise bound in the body is the caller's, which
// holds it as it was stated.
std::optional<CitedStatement> cited_statement(const Request& request, const NamedLaws& laws,
                                              const vir::Reference& reference, std::uint32_t& next_expression_id,
                                              const source::SourceLocation& location, diagnostics::Engine& engine) {
    const auto unread = [&]() -> std::optional<CitedStatement> {
        report(engine, diagnostics::Category::Elaboration, location,
               "what '" + reference.name + "' establishes could not be read",
               "state the proposition, as in 'let h : P = " + reference.name + "(...);' (SPEC.md PROOF-018)");
        return std::nullopt;
    };
    const auto law = [&](vir::LawId id) -> std::optional<CitedStatement> {
        const auto found = std::ranges::find(laws.module.laws, id, &vir::Law::id);
        if (found == laws.module.laws.end())
            return unread();
        CitedStatement cited{found->proposition, {}, found->premise};
        for (const vir::Parameter& parameter : found->parameters)
            cited.parameters.push_back(parameter.type);
        return cited;
    };
    if (const auto* ordinary = std::get_if<vir::LawRef>(&reference.node))
        return law(ordinary->law);
    if (const auto* trusted = std::get_if<vir::TrustedLawRef>(&reference.node))
        return law(trusted->law);
    const auto* proof = std::get_if<vir::ProofRef>(&reference.node);
    if (proof == nullptr)
        return unread();

    const auto target = proof->proof.value;
    const auto projected =
        std::ranges::find_if(request.projection.proof_functions, [target](const frontend::ProofFunction& candidate) {
            return candidate.proof_index == target;
        });
    if (target >= request.syntax.proofs.size() || projected == request.projection.proof_functions.end())
        return unread();
    // The body written for a Law is evidence of that Law, so it states what the
    // Law does: its conclusion under its premise, never the conclusion alone.
    if (const auto& written = request.syntax.proofs[target].inline_law; written.has_value()) {
        if (*written >= request.syntax.laws.size())
            return unread();
        const auto stated = std::ranges::find(laws.module.laws, request.syntax.laws[*written].range, &vir::Law::range);
        std::optional<CitedStatement> cited = stated == laws.module.laws.end() ? unread() : law(stated->id);
        if (cited.has_value())
            cited->law_body = true;
        return cited;
    }
    const clangbridge::Function* function =
        proposition_function(request, projected->name, request.syntax.proofs[target].keyword_location);
    if (function == nullptr || !function->returned_value.has_value())
        return unread();
    ExpressionElaborator reader(next_expression_id, request.cplusplus);
    std::optional<vir::Expr> stated = reader.convert(*function->returned_value);
    if (!stated) {
        report(engine, diagnostics::Category::UnsupportedSemantics, location,
               "what " + vir::describe(reference) + " states is not modeled by this implementation");
        return std::nullopt;
    }
    CitedStatement cited{std::move(*stated), {}, std::nullopt};
    for (const auto& parameter : function->parameters) {
        std::optional<vir::Type> type = convert_type(parameter.type);
        if (!type)
            return unread();
        cited.parameters.push_back(std::move(*type));
    }
    return cited;
}

} // namespace cppl::elaboration::detail::elaborator
