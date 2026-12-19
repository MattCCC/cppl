// A postcondition's entry values, `old(e)` (SPEC.md 11.4, CONTRACT-009,
// VERIFIED-031, JUDGMENT-006).
//
// `old(e)` is `e` evaluated in the function's entry state. The postcondition is
// stated over the parameters, which there denote their post-state values, and
// `result` after them; an entry value reads the same parameters at entry. So
// the postcondition of a function that receives storage by reference is stated over
// one more copy of the parameters, outermost: their entry values. The return path
// instantiates them at the values the function was entered with and a caller at
// the arguments it passed, each as it stood before the call, so `old(x)` is
// never the post-state `x` (obligations/contracts_build.cpp, `postcondition_at`).
//
// The copy is outermost so that a postcondition that writes no `old(...)` is
// the same core proposition at the same indices it always was: the post-state
// parameters and the result keep their de Bruijn indices, and nothing reads the
// entry values.

#include "entry_values.hpp"

#include "cppl/elaboration/index_references.hpp"
#include "cppl/vir/expr.hpp"
#include "lowering.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <optional>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {

namespace {

std::unexpected<Failure> refused(std::string reason, const vir::Expr& at) {
    return std::unexpected(Failure{std::move(reason), at.provenance.range.begin, {}});
}

// The nodes a specification expression is made of. Anything else is a body's
// and has no place in a postcondition.
template <typename Node>
constexpr bool kSpecification =
    std::is_same_v<Node, vir::IntLiteral> || std::is_same_v<Node, vir::Call> || std::is_same_v<Node, vir::Binary> ||
    std::is_same_v<Node, vir::Negation> || std::is_same_v<Node, vir::Minus> || std::is_same_v<Node, vir::Conversion> ||
    std::is_same_v<Node, vir::Projection> || std::is_same_v<Node, vir::Element> ||
    std::is_same_v<Node, vir::Aggregate> || std::is_same_v<Node, vir::FormalEquality> ||
    std::is_same_v<Node, vir::Universal> || std::is_same_v<Node, vir::Existential> ||
    std::is_same_v<Node, vir::Implication> || std::is_same_v<Node, vir::Connective> ||
    std::is_same_v<Node, vir::Conditional> || std::is_same_v<Node, vir::Floating> ||
    std::is_same_v<Node, vir::ElementBound>;

class Scoping {
  public:
    Scoping(std::size_t parameters, bool scoped) : parameters_(parameters), scoped_(scoped) {}

    std::expected<vir::Expr, Failure> rewrite(const vir::Expr& expression, bool entry, unsigned depth) {
        if (depth > kMaxDepth) {
            return refused("this postcondition nests too deeply to state its entry values", expression);
        }
        vir::Expr rewritten = expression;
        const auto move_reference = [&](std::uint32_t& position, std::size_t) {
            if (entry && position == parameters_)
                return false;
            if (scoped_ && (!entry || position >= parameters_)) {
                if (parameters_ > std::numeric_limits<std::uint32_t>::max() - position)
                    return false;
                position += static_cast<std::uint32_t>(parameters_);
            }
            return true;
        };
        if (!elaboration::visit_index_references(rewritten, move_reference))
            return refused("a collection index is outside the scope of its entry value (SPEC.md DEP-009, CONTRACT-009)",
                           expression);
        if (auto* parameter = std::get_if<vir::ParameterRef>(&rewritten.node)) {
            // `result` is the post-state's own: the function had no result
            // when it was entered (SPEC.md 11.4).
            // A parameter read inside `old(...)` is its entry value, at the
            // index it already has; everything else moves past the entry
            // values: the post-state parameters, the result and every
            // quantifier binder, wherever it stands.
            if (!move_reference(parameter->parameter, 0)) {
                if (entry && parameter->parameter == parameters_)
                    return refused(
                        "'old(...)' cannot read 'result', which has no value in the entry state (SPEC.md 11.4)",
                        expression);
                return refused("entry value position exceeds the logical scope (SPEC.md CONTRACT-009)", expression);
            }
            return rewritten;
        }
        if (const auto* snapshot = std::get_if<vir::EntryValue>(&expression.node)) {
            if (entry) {
                return refused("'old(...)' cannot be nested: its operand is already read in the entry state (SPEC.md "
                               "11.4)",
                               expression);
            }
            if (snapshot->operands.size() != 1 || !(snapshot->operands.front().type == expression.type)) {
                return refused("malformed entry value", expression);
            }
            return rewrite(snapshot->operands.front(), true, depth + 1);
        }
        std::optional<Failure> failure;
        std::visit(
            [&](auto& node) {
                using Node = std::decay_t<decltype(node)>;
                if constexpr (!kSpecification<Node>) {
                    failure = Failure{"'" + vir::describe(expression) +
                                          "' is not a specification expression, so the entry values of the "
                                          "postcondition it stands in cannot be stated",
                                      expression.provenance.range.begin,
                                      {}};
                } else {
                    if constexpr (std::is_same_v<Node, vir::Call>) {
                        // A call in a specification writes nothing and tests
                        // nothing at run time.
                        if (!node.effects.empty() || node.validation.has_value()) {
                            failure = Failure{"a call that writes or validates cannot stand in a postcondition "
                                              "stating entry values",
                                              expression.provenance.range.begin,
                                              {}};
                            return;
                        }
                        children(node.arguments, entry, depth, failure);
                    }
                    if constexpr (requires { node.operands; }) {
                        children(node.operands, entry, depth, failure);
                    }
                    if constexpr (requires { node.extent; }) {
                        children(node.extent, entry, depth, failure);
                    }
                    if constexpr (requires { node.body; }) {
                        children(node.body, entry, depth, failure);
                    }
                }
            },
            rewritten.node);
        if (failure.has_value()) {
            return std::unexpected(std::move(*failure));
        }
        return rewritten;
    }

  private:
    static constexpr unsigned kMaxDepth = 1024;

    void children(std::vector<vir::Expr>& nodes, bool entry, unsigned depth, std::optional<Failure>& failure) {
        for (vir::Expr& child : nodes) {
            if (failure.has_value()) {
                return;
            }
            auto rewritten = rewrite(child, entry, depth + 1);
            if (!rewritten) {
                failure = std::move(rewritten.error());
                return;
            }
            child = std::move(*rewritten);
        }
    }

    std::size_t parameters_;
    bool scoped_;
};

} // namespace

bool states_entry_values(const vir::Expr& expression) {
    if (std::holds_alternative<vir::EntryValue>(expression.node)) {
        return true;
    }
    return std::visit(
        [](const auto& node) {
            bool found = false;
            const auto search = [&found](const std::vector<vir::Expr>& children) {
                for (const vir::Expr& child : children) {
                    found = found || states_entry_values(child);
                }
            };
            if constexpr (requires { node.operands; }) {
                search(node.operands);
            }
            if constexpr (requires { node.arguments; }) {
                search(node.arguments);
            }
            if constexpr (requires { node.body; }) {
                search(node.body);
            }
            if constexpr (requires { node.extent; }) {
                search(node.extent);
            }
            return found;
        },
        expression.node);
}

std::expected<vir::Expr, Failure> entry_scoped(const vir::Expr& expression, std::size_t parameters, bool scoped) {
    Scoping scoping(parameters, scoped);
    return scoping.rewrite(expression, false, 0);
}

} // namespace cppl::obligations::detail
