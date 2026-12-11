#include "definedness.hpp"

#include "bits.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"
#include "lowering.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <ranges>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {

namespace {

using Guards = std::vector<std::pair<const vir::Expr*, bool>>;

// A signed machine integer type. `@Z` and `@N` are the integer type of width 0,
// whose arithmetic is exact, so nothing a machine type owes applies to them.
bool is_signed_integer(const vir::Type& type) {
    return type.is_integer() && type.integer_type().is_signed && !type.is_domain();
}

bool is_natural(const vir::Type& type) {
    return type.is_domain() && !type.integer_type().is_signed;
}

kernel::Wide least(const vir::IntType& type) {
    return type.is_signed ? -(kernel::Wide{1} << (type.width - 1)) : kernel::Wide{0};
}

kernel::Wide greatest(const vir::IntType& type) {
    return type.is_signed ? (kernel::Wide{1} << (type.width - 1)) - 1 : (kernel::Wide{1} << type.width) - 1;
}

// Whether converting `from` to `to` may produce a value `to` does not hold,
// where C++ does not define the result as reduction: a signed target.
bool conversion_needs_room(const vir::Type& to, const vir::Type& from) {
    if (!to.is_integer() || !from.is_integer() || !to.integer_type().is_signed || to.is_domain() || from.is_domain()) {
        return false;
    }
    return least(from.integer_type()) < least(to.integer_type()) ||
           greatest(from.integer_type()) > greatest(to.integer_type());
}

// Whether storing a value of `from` into a bit-field whose storage is `to` may
// store one the bit-field does not hold, whatever the signedness: C++ defines
// no reduction there ([expr.ass], [dcl.init]).
bool store_needs_room(const vir::Type& to, const vir::Type& from) {
    if (!to.is_integer() || !from.is_integer() || to.is_domain() || from.is_domain()) {
        return false;
    }
    return least(from.integer_type()) < least(to.integer_type()) ||
           greatest(from.integer_type()) > greatest(to.integer_type());
}

// The conditions `expression` itself owes as an operation, apart from its
// operands'. Appended in the order they are stated.
void own_sites(const vir::Expr& expression, const Guards& guards, std::vector<DefinednessSite>& sites,
               Guarded guarded) {
    const auto site = [&](Definedness kind) {
        sites.push_back(DefinednessSite{&expression, kind, guards});
    };
    // An application of a definition only its preconditions let the formal
    // core unfold owes them at its arguments (SPEC.md PURE-008).
    if (const auto* call = std::get_if<vir::Call>(&expression.node); call != nullptr && guarded != nullptr) {
        const auto applied = std::ranges::find(*guarded, call->callee.usr, &GuardedDefinition::function);
        if (applied != guarded->end()) {
            sites.push_back(DefinednessSite{&expression, Definedness::Precondition, guards, &*applied});
        }
        return;
    }
    if (std::holds_alternative<vir::InitializedRead>(expression.node)) {
        site(Definedness::Initialization);
        return;
    }
    std::ranges::for_each(floating_definedness(expression), site);
    if (const auto* binary = std::get_if<vir::Binary>(&expression.node)) {
        switch (binary->op) {
            case vir::BinaryOp::Add:
            case vir::BinaryOp::Sub:
            case vir::BinaryOp::Mul:
                if (is_signed_integer(expression.type)) {
                    site(Definedness::SignedOverflow);
                }
                if (binary->op == vir::BinaryOp::Sub && is_natural(expression.type)) {
                    site(Definedness::Natural);
                }
                return;
            case vir::BinaryOp::Div:
            case vir::BinaryOp::Rem:
                if (expression.type.is_integer()) {
                    site(Definedness::ZeroDivisor);
                    if (is_signed_integer(expression.type)) {
                        site(Definedness::QuotientOverflow);
                    }
                }
                return;
            case vir::BinaryOp::ShiftLeft:
            case vir::BinaryOp::ShiftRight:
                if (expression.type.is_integer()) {
                    site(Definedness::ShiftCount);
                    // Since C++20 a count in range is all a shift owes.
                    if (is_signed_integer(expression.type) && !binary->every_operand) {
                        site(Definedness::NegativeShift);
                        if (binary->op == vir::BinaryOp::ShiftLeft) {
                            site(Definedness::ShiftOverflow);
                        }
                    }
                }
                return;
            case vir::BinaryOp::Equal:
            case vir::BinaryOp::NotEqual:
            case vir::BinaryOp::Less:
            case vir::BinaryOp::LessEqual:
            case vir::BinaryOp::Greater:
            case vir::BinaryOp::GreaterEqual:
            case vir::BinaryOp::And:
            case vir::BinaryOp::Or:
            case vir::BinaryOp::BitAnd:
            case vir::BinaryOp::BitOr:
            case vir::BinaryOp::BitXor:
                return;
        }
        return;
    }
    if (std::holds_alternative<vir::Minus>(expression.node)) {
        if (is_signed_integer(expression.type)) {
            site(Definedness::SignedOverflow);
        }
        return;
    }
    if (const auto* conversion = std::get_if<vir::Conversion>(&expression.node)) {
        if (conversion->operands.size() == 1 && conversion->stored &&
            store_needs_room(expression.type, conversion->operands[0].type)) {
            site(Definedness::BitField);
        } else if (conversion->operands.size() == 1 && conversion->enumerated &&
                   store_needs_room(expression.type, conversion->operands[0].type)) {
            site(Definedness::Enumeration);
        } else if (conversion->operands.size() == 1 &&
                   conversion_needs_room(expression.type, conversion->operands[0].type)) {
            site(Definedness::Conversion);
        }
        if (conversion->operands.size() == 1 && is_natural(expression.type) &&
            !is_natural(conversion->operands[0].type)) {
            site(Definedness::Natural);
        }
    }
}

void collect(const vir::Expr& expression, Guards& guards, std::vector<DefinednessSite>& sites, Guarded guarded) {
    // `?:` evaluates one arm, selected by its condition, so an operation in an
    // arm is guarded by the condition's outcome. `&&` and `||` rarely stand
    // here: a condition a path is taken on is already split into the routes
    // they select (BOUNDARYEX-001), a value a body computes with them is the
    // `?:` C++ evaluates, and a specification states them as connectives
    // whose operands are each specified. Where one is a value of a pure
    // function's definition or of a specification's term, its operands owe
    // their conditions unguarded, which asks more, never less.
    if (const auto* choice = std::get_if<vir::Conditional>(&expression.node)) {
        if (choice->operands.size() == 3) {
            collect(choice->operands[0], guards, sites, guarded);
            guards.emplace_back(&choice->operands[0], true);
            collect(choice->operands[1], guards, sites, guarded);
            guards.back().second = false;
            collect(choice->operands[2], guards, sites, guarded);
            guards.pop_back();
        }
        return;
    }
    // A subscript's bound wraps the observation it bounds, which already
    // holds the index; the walk evaluates a statement-level bound's own
    // operands where it stands.
    if (const auto* bounded = std::get_if<vir::ElementBound>(&expression.node)) {
        if (bounded->operands.size() == 2) {
            collect(bounded->operands[1], guards, sites, guarded);
        }
        return;
    }
    const bool value = std::visit(
        [](const auto& node) {
            using Node = std::decay_t<decltype(node)>;
            // A struct value assembled from its members evaluates each member's
            // value, so an operation among them owes what it owes anywhere.
            return std::is_same_v<Node, vir::Binary> || std::is_same_v<Node, vir::Negation> ||
                   std::is_same_v<Node, vir::Minus> || std::is_same_v<Node, vir::Conversion> ||
                   std::is_same_v<Node, vir::Call> || std::is_same_v<Node, vir::Projection> ||
                   std::is_same_v<Node, vir::Element> || std::is_same_v<Node, vir::FormalEquality> ||
                   std::is_same_v<Node, vir::Aggregate> || std::is_same_v<Node, vir::InitializedRead> ||
                   std::is_same_v<Node, vir::Floating>;
        },
        expression.node);
    if (!value) {
        return;
    }
    std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.operands; }) {
                for (const vir::Expr& operand : node.operands) {
                    collect(operand, guards, sites, guarded);
                }
            } else if constexpr (requires { node.arguments; }) {
                for (const vir::Expr& argument : node.arguments) {
                    collect(argument, guards, sites, guarded);
                }
            }
        },
        expression.node);
    own_sites(expression, guards, sites, guarded);
}

bool contains(const vir::Expr& root, const vir::Expr& target) {
    if (&root == &target) {
        return true;
    }
    return std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.operands; }) {
                for (const vir::Expr& operand : node.operands) {
                    if (contains(operand, target)) {
                        return true;
                    }
                }
            } else if constexpr (requires { node.arguments; }) {
                for (const vir::Expr& argument : node.arguments) {
                    if (contains(argument, target)) {
                        return true;
                    }
                }
            }
            return false;
        },
        root.node);
}

// The operation as written, without the parentheses a binary operation's
// description wraps itself in.
std::string written(const vir::Expr& expression) {
    std::string text = vir::describe(expression);
    if (std::holds_alternative<vir::Binary>(expression.node) && text.size() >= 2 && text.front() == '(' &&
        text.back() == ')') {
        text = text.substr(1, text.size() - 2);
    }
    return text;
}

std::string operation_name(const vir::Expr& expression) {
    if (const auto* binary = std::get_if<vir::Binary>(&expression.node)) {
        switch (binary->op) {
            case vir::BinaryOp::Add:
                return "addition";
            case vir::BinaryOp::Sub:
                return "subtraction";
            case vir::BinaryOp::Mul:
                return "multiplication";
            default:
                break;
        }
    }
    return "negation";
}

std::unexpected<Failure> malformed(const vir::Expr& expression) {
    return std::unexpected(
        Failure{"malformed operation '" + written(expression) + "'", expression.provenance.range.begin, {}});
}

kernel::Proposition holds(kernel::PrimOp op, const kernel::IntType& type, kernel::Term lhs, kernel::Term rhs) {
    return kernel::predicate(kernel::Term::primitive(op, type, {std::move(lhs), std::move(rhs)}), true);
}

// Whether the kernel's own normalization decides the condition true: every
// equality it states has sides of one normal form. Such a condition adds
// nothing to a specification it is conjoined into, so it is left out, which
// keeps a condition on constants, `x / 2` owing `2 != 0`, from cluttering what
// the specification states. A term naming a definition is not normalized here
// and so is never judged true.
bool evidently_true(const kernel::Proposition& proposition) {
    if (const auto* equality = std::get_if<kernel::Eq>(&proposition.node)) {
        const kernel::Context none;
        const auto lhs = kernel::normalize(none, equality->lhs);
        const auto rhs = kernel::normalize(none, equality->rhs);
        return lhs && rhs && *lhs == *rhs;
    }
    if (const auto* conjunction = std::get_if<kernel::And>(&proposition.node)) {
        return evidently_true(*conjunction->left) && evidently_true(*conjunction->right);
    }
    if (const auto* implication = std::get_if<kernel::Implies>(&proposition.node)) {
        return evidently_true(*implication->conclusion);
    }
    return false;
}

} // namespace

std::vector<DefinednessSite> definedness_sites(const vir::Expr& expression, Guarded guarded) {
    std::vector<DefinednessSite> sites;
    Guards guards;
    collect(expression, guards, sites, guarded);
    return sites;
}

std::optional<DefinednessSite> first_definedness_site(const vir::Expr& body, Guarded guarded) {
    std::vector<DefinednessSite> sites;
    own_sites(body, {}, sites, guarded);
    if (!sites.empty()) {
        return sites.front();
    }
    return std::visit(
        [guarded](const auto& node) {
            std::optional<DefinednessSite> found;
            const auto search = [&found, guarded](const std::vector<vir::Expr>& children) {
                for (const vir::Expr& child : children) {
                    if (!found) {
                        found = first_definedness_site(child, guarded);
                    }
                }
            };
            if constexpr (requires { node.operands; }) {
                search(node.operands);
            }
            if constexpr (requires { node.arguments; }) {
                search(node.arguments);
            }
            if constexpr (requires { node.extent; }) {
                search(node.extent);
            }
            if constexpr (requires { node.body; }) {
                search(node.body);
            }
            return found;
        },
        body.node);
}

bool sequenced_before(const DefinednessSite& site, const vir::Expr& call) {
    if (site.operation != nullptr && contains(*site.operation, call)) {
        return true;
    }
    for (const auto& [guard, taken] : site.guards) {
        if (contains(*guard, call)) {
            return true;
        }
    }
    return false;
}

namespace {

// `condition` where the site is evaluated: under each condition that selects
// the arm of a `?:` the site stands in.
std::expected<kernel::Proposition, Failure> guarded(const DefinednessSite& site, kernel::Proposition condition,
                                                    const TermLowerer& lower) {
    for (const auto& [guard, taken] : std::ranges::reverse_view(site.guards)) {
        auto selected = lower(*guard);
        if (!selected) {
            return std::unexpected(selected.error());
        }
        condition = kernel::Proposition::implication(kernel::predicate(*selected, taken), std::move(condition));
    }
    return condition;
}

// What a read of a possibly unassigned local owes: that the path assigned it.
// Where the path's flag is the `false` its declaration gave it, the read is
// defined only if the path is never taken, which is what is owed.
std::expected<kernel::Proposition, Failure> initialized(const vir::Expr& operation, const TermLowerer& lower) {
    const auto* checked = std::get_if<vir::InitializedRead>(&operation.node);
    if (checked == nullptr || checked->operands.size() != 2 || !checked->operands[0].type.is_boolean()) {
        return malformed(operation);
    }
    auto flag = lower(checked->operands[0]);
    if (!flag) {
        return std::unexpected(flag.error());
    }
    if (*flag == kernel::Term::literal(kernel::kBoolean, 0)) {
        return kernel::Proposition::falsity();
    }
    return kernel::predicate(*flag, true);
}

// What an application of a guarded definition owes: its precondition, stated
// over its parameters, at the arguments the application passes.
std::expected<kernel::Proposition, Failure> applied(const DefinednessSite& site, const TermLowerer& lower) {
    const auto* call = std::get_if<vir::Call>(&site.operation->node);
    if (call == nullptr || site.applied == nullptr || call->arguments.size() != site.applied->parameters.size()) {
        return malformed(*site.operation);
    }
    kernel::Proposition condition = site.applied->precondition;
    for (const kernel::Type& parameter : std::views::reverse(site.applied->parameters)) {
        condition = kernel::Proposition::for_all(parameter, std::move(condition));
    }
    for (const vir::Expr& argument : call->arguments) {
        auto value = lower(argument);
        if (!value) {
            return std::unexpected(value.error());
        }
        condition = kernel::instantiate(*std::get<kernel::Forall>(condition.node).body, *value);
    }
    return condition;
}

} // namespace

std::expected<kernel::Proposition, Failure> definedness_condition(const DefinednessSite& site,
                                                                  const TermLowerer& lower) {
    const vir::Expr& operation = *site.operation;
    if (site.kind == Definedness::Precondition) {
        auto condition = applied(site, lower);
        if (!condition) {
            return condition;
        }
        return guarded(site, std::move(*condition), lower);
    }
    if (site.kind == Definedness::Initialization) {
        auto condition = initialized(operation, lower);
        if (!condition) {
            return condition;
        }
        return guarded(site, std::move(*condition), lower);
    }
    if (is_floating(site.kind)) {
        return floating_condition(site, lower).and_then([&](kernel::Proposition condition) {
            return guarded(site, std::move(condition), lower);
        });
    }
    const std::optional<kernel::Type> type = core_type(operation.type);
    if (!type || !type->is_integer()) {
        return malformed(operation);
    }
    const kernel::IntType integer = type->integer_type();
    const auto lowered = [&](std::size_t index) -> std::expected<kernel::Term, Failure> {
        return std::visit(
            [&](const auto& node) -> std::expected<kernel::Term, Failure> {
                if constexpr (requires { node.operands; }) {
                    if (index < node.operands.size()) {
                        return lower(node.operands[index]);
                    }
                }
                return malformed(operation);
            },
            operation.node);
    };

    std::optional<kernel::Proposition> condition;
    switch (site.kind) {
        case Definedness::SignedOverflow: {
            if (std::holds_alternative<vir::Minus>(operation.node)) {
                auto operand = lowered(0);
                if (!operand) {
                    return std::unexpected(operand.error());
                }
                condition =
                    holds(kernel::PrimOp::SubFits, integer, kernel::Term::literal(integer, 0), std::move(*operand));
                break;
            }
            const auto* binary = std::get_if<vir::Binary>(&operation.node);
            if (binary == nullptr) {
                return malformed(operation);
            }
            auto lhs = lowered(0);
            auto rhs = lowered(1);
            if (!lhs || !rhs) {
                return std::unexpected(!lhs ? lhs.error() : rhs.error());
            }
            const kernel::PrimOp representable = binary->op == vir::BinaryOp::Add   ? kernel::PrimOp::AddFits
                                                 : binary->op == vir::BinaryOp::Sub ? kernel::PrimOp::SubFits
                                                                                    : kernel::PrimOp::MulFits;
            condition = holds(representable, integer, std::move(*lhs), std::move(*rhs));
            break;
        }
        case Definedness::ZeroDivisor: {
            auto divisor = lowered(1);
            if (!divisor) {
                return std::unexpected(divisor.error());
            }
            condition =
                holds(kernel::PrimOp::NotEqual, integer, std::move(*divisor), kernel::Term::literal(integer, 0));
            break;
        }
        case Definedness::QuotientOverflow: {
            auto dividend = lowered(0);
            auto divisor = lowered(1);
            if (!dividend || !divisor) {
                return std::unexpected(!dividend ? dividend.error() : divisor.error());
            }
            condition = kernel::Proposition::implication(
                holds(kernel::PrimOp::Equal, integer, std::move(*dividend),
                      kernel::Term::literal(integer, least(operation.type.integer_type()))),
                holds(kernel::PrimOp::NotEqual, integer, std::move(*divisor), kernel::Term::literal(integer, -1)));
            break;
        }
        // `a - b` of `@N` is a natural number exactly where `b <= a`, and
        // `@N(x)` where `0 <= x`, at the type `x` has (SPEC.md CXXTYPE-012).
        case Definedness::Natural: {
            if (const auto* conversion = std::get_if<vir::Conversion>(&operation.node)) {
                const std::optional<kernel::Type> from =
                    conversion->operands.size() == 1 ? core_type(conversion->operands[0].type) : std::nullopt;
                auto operand = lowered(0);
                if (!from || !from->is_integer() || !operand) {
                    return operand ? malformed(operation) : std::unexpected(operand.error());
                }
                condition = holds(kernel::PrimOp::LessEqual, from->integer_type(),
                                  kernel::Term::literal(from->integer_type(), 0), std::move(*operand));
                break;
            }
            auto lhs = lowered(0);
            auto rhs = lowered(1);
            if (!lhs || !rhs) {
                return std::unexpected(!lhs ? lhs.error() : rhs.error());
            }
            condition = holds(kernel::PrimOp::LessEqual, integer, std::move(*rhs), std::move(*lhs));
            break;
        }
        case Definedness::ShiftCount: {
            const auto* binary = std::get_if<vir::Binary>(&operation.node);
            if (binary == nullptr || binary->operands.size() != 2 || !binary->operands[1].type.is_integer()) {
                return malformed(operation);
            }
            const vir::Expr& count = binary->operands[1];
            const std::optional<kernel::Type> count_type = core_type(count.type);
            if (!count_type || !count_type->is_integer()) {
                return malformed(operation);
            }
            auto amount = lower(count);
            if (!amount) {
                return std::unexpected(amount.error());
            }
            // Each bound is stated at the count's own type, and only where
            // the type reaches past it.
            const kernel::IntType stated = count_type->integer_type();
            if (count.type.integer_type().is_signed) {
                condition = holds(kernel::PrimOp::LessEqual, stated, kernel::Term::literal(stated, 0), *amount);
            }
            if (kernel::maximum_value(stated) >= integer.width) {
                kernel::Proposition below = holds(kernel::PrimOp::Less, stated, std::move(*amount),
                                                  kernel::Term::literal(stated, integer.width));
                condition = condition ? kernel::Proposition::conjunction(std::move(*condition), std::move(below))
                                      : std::move(below);
            }
            if (!condition) {
                condition = holds(kernel::PrimOp::Equal, stated, kernel::Term::literal(stated, 0),
                                  kernel::Term::literal(stated, 0));
            }
            break;
        }
        case Definedness::NegativeShift: {
            auto shifted = lowered(0);
            if (!shifted) {
                return std::unexpected(shifted.error());
            }
            condition =
                holds(kernel::PrimOp::LessEqual, integer, kernel::Term::literal(integer, 0), std::move(*shifted));
            break;
        }
        case Definedness::ShiftOverflow: {
            const auto* binary = std::get_if<vir::Binary>(&operation.node);
            if (binary == nullptr || binary->operands.size() != 2 || !binary->operands[1].type.is_integer()) {
                return malformed(operation);
            }
            const std::optional<kernel::Type> count_type = core_type(binary->operands[1].type);
            if (!count_type || !count_type->is_integer()) {
                return malformed(operation);
            }
            auto shifted = lowered(0);
            auto count = lowered(1);
            if (!shifted || !count) {
                return std::unexpected(!shifted ? shifted.error() : count.error());
            }
            if (const std::optional<std::string> oversized =
                    oversized_bit_term(shift_nodes(true, binary->every_operand, integer, *shifted, *count), true)) {
                return std::unexpected(Failure{
                    "'" + written(operation) + "' is not stated: " + *oversized, operation.provenance.range.begin, {}});
            }
            // A nonnegative value shifted left by `k` stays within the type
            // exactly when it is at most the type's greatest value shifted
            // right by `k`.
            kernel::Term bound =
                by_count(integer, count_type->integer_type(), *count, integer.width, [&](std::uint16_t position) {
                    return kernel::Term::literal(integer, greatest_shifted(integer, position));
                });
            condition = holds(kernel::PrimOp::LessEqual, integer, std::move(*shifted), std::move(bound));
            break;
        }
        // A bit-field store, and a cast to an enumeration without a fixed
        // underlying type, owe the same bounds, at a target of either
        // signedness.
        case Definedness::Conversion:
        case Definedness::BitField:
        case Definedness::Enumeration: {
            const auto* conversion = std::get_if<vir::Conversion>(&operation.node);
            if (conversion == nullptr || conversion->operands.size() != 1) {
                return malformed(operation);
            }
            const vir::Expr& operand = conversion->operands[0];
            const std::optional<kernel::Type> source = core_type(operand.type);
            if (!source || !source->is_integer() || !operand.type.is_integer()) {
                return malformed(operation);
            }
            auto value = lower(operand);
            if (!value) {
                return std::unexpected(value.error());
            }
            // Each side is stated at the source type, and only where the
            // source type reaches past it, so each bound is one of its values.
            const vir::IntType& from = operand.type.integer_type();
            const vir::IntType& to = operation.type.integer_type();
            const kernel::IntType stated = source->integer_type();
            if (least(from) < least(to)) {
                condition = holds(kernel::PrimOp::LessEqual, stated, kernel::Term::literal(stated, least(to)), *value);
            }
            if (greatest(from) > greatest(to)) {
                kernel::Proposition upper =
                    holds(kernel::PrimOp::LessEqual, stated, *value, kernel::Term::literal(stated, greatest(to)));
                condition = condition ? kernel::Proposition::conjunction(std::move(*condition), std::move(upper))
                                      : std::move(upper);
            }
            break;
        }
        case Definedness::Initialization:
        case Definedness::Precondition:
        case Definedness::FloatDivisor:
        case Definedness::FloatRange:
        case Definedness::FloatTruncation:
            // Stated above, apart from the integer operations.
            return malformed(operation);
    }
    if (!condition) {
        return malformed(operation);
    }
    return guarded(site, std::move(*condition), lower);
}

std::vector<std::string> explain(const DefinednessSite& site) {
    const vir::Expr& operation = *site.operation;
    const std::string type = vir::spelled(operation.type);
    switch (site.kind) {
        case Definedness::FloatDivisor:
        case Definedness::FloatRange:
        case Definedness::FloatTruncation:
            return explain_floating(site);
        case Definedness::SignedOverflow:
            return {"signed overflow: '" + written(operation) + "' on the signed type '" + type +
                        "' is not shown to stay within '" + type + "'",
                    "C++ leaves a signed " + operation_name(operation) +
                        " undefined unless its exact result is a value of its type, so every evaluation owes that "
                        "it is (SPEC.md ARITH-006, DEFINEDBEHAVIOR-001)"};
        case Definedness::ZeroDivisor: {
            const auto* binary = std::get_if<vir::Binary>(&operation.node);
            const std::string divisor =
                binary != nullptr && binary->operands.size() == 2 ? written(binary->operands[1]) : "the divisor";
            return {"division by zero: the divisor '" + divisor + "' of '" + written(operation) + "' ('" + type +
                        "') is not shown to be nonzero",
                    "C++ leaves '/' and '%' by zero undefined, so every evaluation owes a nonzero divisor (SPEC.md "
                    "ARITH-007, DEFINEDBEHAVIOR-002)"};
        }
        case Definedness::QuotientOverflow:
            return {"signed division overflow: '" + written(operation) + "' on the signed type '" + type +
                        "' is not shown to avoid the least value of '" + type + "' divided by -1",
                    "that quotient is not a value of the type, and C++ leaves both '/' and '%' of the pair "
                    "undefined (SPEC.md ARITH-007, DEFINEDBEHAVIOR-003)"};
        case Definedness::Natural: {
            const auto* conversion = std::get_if<vir::Conversion>(&operation.node);
            if (conversion != nullptr && conversion->operands.size() == 1) {
                return {"negative natural number: '" + written(conversion->operands[0]) +
                            "' is not shown to be nonnegative, so @N(" + written(conversion->operands[0]) +
                            ") is not a natural number",
                        "@N(x) is the value of x as a natural number, which requires proof that it is nonnegative "
                        "(SPEC.md 19.1)"};
            }
            return {"negative natural number: '" + written(operation) + "' on @N is not shown to be nonnegative",
                    "@N subtraction requires proof that the result remains a natural number (SPEC.md 19.1)"};
        }
        case Definedness::Conversion: {
            const auto* conversion = std::get_if<vir::Conversion>(&operation.node);
            const vir::Expr* operand =
                conversion != nullptr && conversion->operands.size() == 1 ? &conversion->operands[0] : nullptr;
            return {"unrepresentable conversion: '" + (operand != nullptr ? written(*operand) : written(operation)) +
                        "' of type '" + (operand != nullptr ? vir::spelled(operand->type) : type) +
                        "' is not shown to be a value of '" + type + "', to which it is " +
                        (conversion != nullptr && conversion->written ? "cast" : "implicitly converted"),
                    "a value converted to a signed type that cannot hold it is implementation-defined before "
                    "C++20 and reduced since; verification requires it to fit in every mode (SPEC.md ARITH-008)"};
        }
        case Definedness::BitField: {
            const auto* conversion = std::get_if<vir::Conversion>(&operation.node);
            const vir::Expr* operand =
                conversion != nullptr && conversion->operands.size() == 1 ? &conversion->operands[0] : nullptr;
            const std::string bits =
                operation.type.is_integer()
                    ? std::string(operation.type.integer_type().is_signed ? "signed " : "unsigned ") +
                          std::to_string(operation.type.integer_type().width) + "-bit"
                    : type;
            return {"unrepresentable bit-field store: '" +
                        (operand != nullptr ? written(*operand) : written(operation)) + "' of type '" +
                        (operand != nullptr ? vir::spelled(operand->type) : type) +
                        "' is not shown to be a value of the " + bits + " bit-field it is stored into",
                    "a bit-field given a value it cannot represent holds an implementation-defined value "
                    "(C++20 [expr.ass], [dcl.init]), signed or not; verification requires the value to fit in "
                    "every mode (SPEC.md ARITH-008, DECLCOVER-011)"};
        }
        case Definedness::Enumeration: {
            const auto* conversion = std::get_if<vir::Conversion>(&operation.node);
            const vir::Expr* operand =
                conversion != nullptr && conversion->operands.size() == 1 ? &conversion->operands[0] : nullptr;
            const std::string values = operation.type.is_integer()
                                           ? kernel::describe(least(operation.type.integer_type())) + " to " +
                                                 kernel::describe(greatest(operation.type.integer_type()))
                                           : "its values";
            return {"unrepresentable enumeration value: '" +
                        (operand != nullptr ? written(*operand) : written(operation)) + "' of type '" +
                        (operand != nullptr ? vir::spelled(operand->type) : type) +
                        "' is not shown to be a value of '" + type + "', whose values are " + values,
                    "an unscoped enumeration without a fixed underlying type holds the values of the narrowest "
                    "integer type that holds its enumerators, and C++ leaves a cast of any other value to it "
                    "undefined ([dcl.enum], [expr.static.cast]; SPEC.md ARITH-008, DECLCOVER-007)"};
        }
        case Definedness::ShiftCount: {
            const auto* binary = std::get_if<vir::Binary>(&operation.node);
            const bool counted = binary != nullptr && binary->operands.size() == 2;
            const std::string count = counted ? written(binary->operands[1]) : "the count";
            const std::string width =
                operation.type.is_integer() ? std::to_string(operation.type.integer_type().width) : "its width";
            return {"invalid shift count: the count '" + count + "' of '" + written(operation) +
                        "' is not shown to be at least 0 and less than " + width + ", the width of '" + type + "'",
                    "C++ leaves a shift by a negative count, or by the width of the promoted left operand or more, "
                    "undefined, so every evaluation owes a count in range (SPEC.md ARITH-005, DEFINEDBEHAVIOR-004)"};
        }
        case Definedness::NegativeShift: {
            const auto* binary = std::get_if<vir::Binary>(&operation.node);
            const std::string shifted =
                binary != nullptr && !binary->operands.empty() ? written(binary->operands[0]) : "the operand";
            return {"negative shift operand: '" + shifted + "' of '" + written(operation) + "' on the signed type '" +
                        type + "' is not shown to be nonnegative",
                    "before C++20 a left shift of a negative value is undefined and a right shift of one "
                    "implementation-defined; verification requires a nonnegative operand in those modes, and "
                    "C++20 defines both (SPEC.md ARITH-005, DEFINEDBEHAVIOR-005)"};
        }
        case Definedness::ShiftOverflow:
            return {"signed left shift overflow: '" + written(operation) + "' on the signed type '" + type +
                        "' is not shown to stay within '" + type + "'",
                    "before C++20 a signed left shift whose result the type cannot hold is undefined or reduced "
                    "by an implementation-defined conversion; verification requires it to fit in those modes, and "
                    "C++20 defines it as the reduced value (SPEC.md ARITH-005, DEFINEDBEHAVIOR-005)"};
        case Definedness::Precondition: {
            const auto* call = std::get_if<vir::Call>(&operation.node);
            const std::string name = site.applied != nullptr ? site.applied->name : "the function";
            return {"precondition of '" + name + "' at '" + written(operation) +
                        "': " + (site.applied != nullptr ? "'" + site.applied->statement + "'" : "it") +
                        " is not shown to hold of " +
                        (call != nullptr && call->arguments.size() == 1 ? "its argument" : "its arguments"),
                    "a verified pure function's definition is unfolded only where its preconditions hold, so a "
                    "specification that applies it owes them at its arguments, and nothing supposes them there "
                    "(SPEC.md PURE-008, SPECEXPR-003)"};
        }
        case Definedness::Initialization: {
            const auto* checked = std::get_if<vir::InitializedRead>(&operation.node);
            const vir::PlaceRef* read = checked != nullptr && checked->operands.size() == 2
                                            ? std::get_if<vir::PlaceRef>(&checked->operands[1].node)
                                            : nullptr;
            const std::string local = read != nullptr ? vir::describe(read->place) : "this local";
            if (checked != nullptr && checked->site == vir::InitializedRead::Site::Member) {
                return {"read of a member before it is initialized: '" + local +
                            "' is not shown to have been assigned on every path that reaches this read",
                        "a constructor's object holds no value until its construction gives it one: each member "
                        "in declaration order from its mem-initializer or its default member initializer, then "
                        "the body's writes; reading a member before then is undefined (SPEC.md CONTRACT-011, "
                        "DEFINEDBEHAVIOR-010)"};
            }
            if (checked != nullptr && checked->site == vir::InitializedRead::Site::Constructed) {
                return {"read of a member its constructor left uninitialized: '" + local +
                            "' is not shown to have been assigned on every path that reaches this read",
                        "a constructor tells its callers which members it initializes; any other holds an "
                        "indeterminate value until it is assigned, and C++ leaves reading one undefined (SPEC.md "
                        "CONTRACT-011, DEFINEDBEHAVIOR-010)"};
            }
            if (checked != nullptr && checked->site == vir::InitializedRead::Site::Return) {
                return {"member '" + local +
                            "', which this constructor initializes, is not shown to have been assigned on every path "
                            "by which it returns",
                        "a constructor tells its callers which members it initializes: those a mem-initializer or "
                        "a default member initializer gives a value, and those its body writes; each is owed "
                        "assigned wherever it returns normally, and a refined member is owed its predicate there "
                        "(SPEC.md CONTRACT-011, REFINEOBL-007, DEFINEDBEHAVIOR-010)"};
            }
            if (checked != nullptr && checked->site == vir::InitializedRead::Site::Parameter) {
                return {"read of parameter '" + local + "' before this function assigns it",
                        "a function that assigns a reference parameter for its caller on every path by which it "
                        "returns may be handed a local holding no value yet, so it may not read the parameter "
                        "before it assigns it (SPEC.md VERIFIED-041, DEFINEDBEHAVIOR-010)"};
            }
            if (checked != nullptr && checked->site == vir::InitializedRead::Site::Assigned) {
                return {"parameter '" + local +
                            "', which this function assigns for its caller, is not shown to have been assigned on "
                            "every path by which it returns",
                        "a caller may hand such a parameter a local declared without an initializer and read the "
                        "local after the call, so every normal return owes it assigned (SPEC.md VERIFIED-041, "
                        "DEFINEDBEHAVIOR-010)"};
            }
            if (checked != nullptr && checked->site == vir::InitializedRead::Site::Handed) {
                return {"local '" + local +
                            "', declared without an initializer, is handed by reference to a call that is not shown "
                            "to assign it before reading it, and is not shown to have been assigned before the call",
                        "binding a reference gives the local no value (SPEC.md VERIFIED-033); it may be handed "
                        "unassigned only to a verified function of this unit whose definition assigns that "
                        "parameter, before any other use of it, on every path by which it returns, which its own "
                        "verification checks (SPEC.md VERIFIED-041, DEFINEDBEHAVIOR-010, STORAGE-004)"};
            }
            if (checked != nullptr && checked->site == vir::InitializedRead::Site::Destroyed) {
                return {"the destructor run where its object's lifetime ends reads member '" + local +
                            "', which is not shown to have been assigned on every path that reaches that end",
                        "a destructor runs on its object where the object's lifetime ends and is handed each of its "
                        "members, as any member function is; a member holding an indeterminate value there is read "
                        "undefined (SPEC.md CLASS-005, DEFINEDBEHAVIOR-010)"};
            }
            return {"read of an uninitialized local: '" + local +
                        "', declared without an initializer, is not shown to have been assigned on every path "
                        "that reaches this read",
                    "a local declared without an initializer holds an indeterminate value until it is assigned, "
                    "and C++ leaves reading one undefined, so every evaluation of a read owes that the local was "
                    "assigned before it (SPEC.md DEFINEDBEHAVIOR-010, STORAGE-004)"};
        }
    }
    return {"an operation is not shown to have defined behavior"};
}

std::expected<std::optional<kernel::Proposition>, Failure> definedness_of(const vir::Expr& expression,
                                                                          const TermLowerer& lower, Guarded guarded) {
    std::optional<kernel::Proposition> defined;
    // One condition stated twice, such as the same conversion of both sides of
    // an equality, is stated once.
    std::vector<kernel::Proposition> stated;
    for (const DefinednessSite& site : definedness_sites(expression, guarded)) {
        auto condition = definedness_condition(site, lower);
        if (!condition) {
            return std::unexpected(condition.error());
        }
        if (evidently_true(*condition) || std::ranges::find(stated, *condition) != stated.end()) {
            continue;
        }
        stated.push_back(*condition);
        defined = defined ? kernel::Proposition::conjunction(std::move(*defined), std::move(*condition))
                          : std::move(*condition);
    }
    return defined;
}

std::optional<kernel::Proposition> conjoined(std::optional<kernel::Proposition> left,
                                             std::optional<kernel::Proposition> right) {
    if (!left.has_value()) {
        return right;
    }
    if (!right.has_value()) {
        return left;
    }
    return kernel::Proposition::conjunction(std::move(*left), std::move(*right));
}

kernel::Proposition requiring(std::optional<kernel::Proposition> requirement, kernel::Proposition stated) {
    if (!requirement.has_value()) {
        return stated;
    }
    return kernel::Proposition::conjunction(std::move(*requirement), std::move(stated));
}

Specification combine(Combination combination, Specification left, Specification right) {
    // What is owed of the second operand where the first selects it.
    const auto selected = [&](auto form) -> std::optional<kernel::Proposition> {
        if (!right.required.has_value()) {
            return std::nullopt;
        }
        return form(left.stated, *right.required);
    };
    switch (combination) {
        case Combination::Conjunction: {
            auto required = conjoined(left.required, selected(kernel::Proposition::implication));
            return {kernel::Proposition::conjunction(std::move(left.stated), std::move(right.stated)),
                    std::move(required)};
        }
        case Combination::Disjunction: {
            auto required = conjoined(left.required, selected(kernel::Proposition::disjunction));
            return {requiring(std::move(left.required),
                              kernel::Proposition::disjunction(std::move(left.stated), std::move(right.stated))),
                    std::move(required)};
        }
        case Combination::Implication: {
            auto required = conjoined(left.required, selected(kernel::Proposition::implication));
            return {requiring(std::move(left.required),
                              kernel::Proposition::implication(std::move(left.stated), std::move(right.stated))),
                    std::move(required)};
        }
        case Combination::Equivalence:
            break;
    }
    auto required = conjoined(std::move(left.required), std::move(right.required));
    return {requiring(required,
                      kernel::Proposition::conjunction(kernel::Proposition::implication(left.stated, right.stated),
                                                       kernel::Proposition::implication(right.stated, left.stated))),
            std::move(required)};
}

std::expected<Specification, Failure> specification(const vir::Expr& condition, const TermLowerer& lower,
                                                    Guarded guarded) {
    // `A && B` and `A || B` in a specification state the conjunction and the
    // disjunction of what their operands state (SPEC.md 7.6, 7.8, EXPR-016),
    // and a loop invariant's implication, equivalence, conjunction or
    // disjunction of propositions the proposition its connective forms,
    // exactly as a contract clause's connective does (`lower_proposition`).
    // Which operand holds never hides that another is undefined where C++
    // would evaluate it (SPECEXPR-002, ARITH-010): `combine`.
    const vir::Expr* left = nullptr;
    const vir::Expr* right = nullptr;
    Combination combination = Combination::Conjunction;
    if (const auto* binary = std::get_if<vir::Binary>(&condition.node);
        binary != nullptr && (binary->op == vir::BinaryOp::And || binary->op == vir::BinaryOp::Or) &&
        binary->operands.size() == 2 && condition.type.is_boolean() && binary->operands[0].type.is_boolean() &&
        binary->operands[1].type.is_boolean()) {
        left = &binary->operands[0];
        right = &binary->operands[1];
        combination = binary->op == vir::BinaryOp::And ? Combination::Conjunction : Combination::Disjunction;
    } else if (const auto* implication = std::get_if<vir::Implication>(&condition.node);
               implication != nullptr && condition.type.is_proposition() && implication->operands.size() == 2) {
        left = &implication->operands[0];
        right = &implication->operands[1];
        combination = Combination::Implication;
    } else if (const auto* connective = std::get_if<vir::Connective>(&condition.node);
               connective != nullptr && condition.type.is_proposition() && connective->operands.size() == 2) {
        left = &connective->operands[0];
        right = &connective->operands[1];
        switch (connective->kind) {
            case vir::Connective::Kind::Conjunction:
                combination = Combination::Conjunction;
                break;
            case vir::Connective::Kind::Disjunction:
                combination = Combination::Disjunction;
                break;
            case vir::Connective::Kind::Equivalence:
                combination = Combination::Equivalence;
                break;
        }
    } else {
        auto term = lower(condition);
        if (!term) {
            return std::unexpected(term.error());
        }
        auto required = definedness_of(condition, lower, guarded);
        if (!required) {
            return std::unexpected(required.error());
        }
        return Specification{requiring(*required, kernel::predicate(*term, true)), std::move(*required)};
    }
    auto first = specification(*left, lower, guarded);
    if (!first) {
        return first;
    }
    auto second = specification(*right, lower, guarded);
    if (!second) {
        return second;
    }
    return combine(combination, std::move(*first), std::move(*second));
}

std::expected<kernel::Proposition, Failure> specified(const vir::Expr& condition, const TermLowerer& lower,
                                                      Guarded guarded) {
    auto lowered = specification(condition, lower, guarded);
    if (!lowered) {
        return std::unexpected(lowered.error());
    }
    return std::move(lowered->stated);
}

std::expected<kernel::Proposition, Failure> specified(const vir::Expr& expression, kernel::Proposition stated,
                                                      const TermLowerer& lower, Guarded guarded) {
    auto defined = definedness_of(expression, lower, guarded);
    if (!defined) {
        return std::unexpected(defined.error());
    }
    if (!defined->has_value()) {
        return stated;
    }
    return kernel::Proposition::conjunction(std::move(**defined), std::move(stated));
}

} // namespace cppl::obligations::detail
