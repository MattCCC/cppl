#include "definedness.hpp"

#include "bits.hpp"
#include "contracts_conditions.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/math_domain.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/types.hpp"
#include "definedness_limits.hpp"
#include "exact_counts.hpp"
#include "library.hpp"
#include "lowering.hpp"
#include "math_collections.hpp"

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
        if (call->library.has_value() && source::is_sum(call->library->container) &&
            call->library->operation == source::LibraryOperation::Get) {
            site(Definedness::PayloadState);
            return;
        }
        const auto applied = std::ranges::find(*guarded, call->callee.usr, &GuardedDefinition::function);
        if (applied != guarded->end()) {
            sites.push_back(DefinednessSite{&expression, Definedness::Precondition, guards, &*applied});
        }
        return;
    }
    if (std::holds_alternative<vir::ElementBound>(expression.node)) {
        site(Definedness::ElementIndex);
        return;
    }
    if (std::holds_alternative<vir::InitializedRead>(expression.node)) {
        site(Definedness::Initialization);
        return;
    }
    std::ranges::for_each(floating_definedness(expression), site);
    if (const auto* equality = std::get_if<vir::FormalEquality>(&expression.node);
        equality != nullptr && math_collections::requires_membership(equality->operand_type)) {
        site(Definedness::FormalMembership);
        return;
    }
    if (math_collections::length_subject(expression) != nullptr) {
        site(Definedness::CollectionAccess);
        return;
    }
    if (const auto* element = std::get_if<vir::Element>(&expression.node);
        element != nullptr && element->operands.size() == 2 &&
        source::math_domain(element->operands[0].type.representation.identity) == source::MathDomain::Lookup) {
        const auto access = math_collections::access(expression);
        // Malformed metadata is refused by the condition builder. Membership
        // queries themselves are total, except for formation of a natural key.
        if (!access || access->partial || math_collections::requires_membership(*access->key_type) ||
            math_collections::requires_membership(*access->result_type))
            site(Definedness::CollectionAccess);
        return;
    }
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
            // `__builtin_*_overflow` is defined for every operand value: it
            // stores the wrapped result and returns whether it wrapped
            // (SPEC.md ARITH-015).
            case vir::BinaryOp::AddWrapping:
            case vir::BinaryOp::SubWrapping:
            case vir::BinaryOp::MulWrapping:
            case vir::BinaryOp::AddOverflows:
            case vir::BinaryOp::SubOverflows:
            case vir::BinaryOp::MulOverflows:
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
    // whose operands are each specified.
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
    // Where one stands in a specification's term, beneath `!` or compared as
    // a value, C++ evaluates its second operand only where the first selects
    // it, as the arm of `a ? b : false` or `a ? true : b`: where the first
    // holds for `&&`, where it fails for `||` (SPECEXPR-002, ARITH-010). A
    // pure function's definition owes nothing, so one evaluating such an
    // operation anywhere is refused (`first_definedness_site`, ARITH-011).
    if (const auto* binary = std::get_if<vir::Binary>(&expression.node);
        binary != nullptr && (binary->op == vir::BinaryOp::And || binary->op == vir::BinaryOp::Or) &&
        binary->operands.size() == 2 && binary->operands[0].type.is_boolean()) {
        collect(binary->operands[0], guards, sites, guarded);
        guards.emplace_back(&binary->operands[0], binary->op == vir::BinaryOp::And);
        collect(binary->operands[1], guards, sites, guarded);
        guards.pop_back();
        return;
    }
    // The path walk emits a statement bound directly. A bound embedded
    // in a specification or another value has no statement of its own.
    // Even a singleton selection can erase the index from the selected
    // term, so visit the original index and extent as well.
    if (const auto* bounded = std::get_if<vir::ElementBound>(&expression.node)) {
        if (bounded->operands.size() == 2 && bounded->extent.size() == 1) {
            collect(bounded->operands.front(), guards, sites, guarded);
            collect(bounded->extent.front(), guards, sites, guarded);
            collect(bounded->operands.back(), guards, sites, guarded);
        }
        own_sites(expression, guards, sites, guarded);
        return;
    }
    const bool value = std::visit(
        [](const auto& node) {
            using Node = std::decay_t<decltype(node)>;
            // An expression can bind a value and then evaluate its body.
            // In particular a comma's discarded left operand still owes
            // every condition of its evaluation (EXPR-020, ARITH-010).
            // A later PlaceRef is a read, not a second evaluation.
            // A struct value assembled from its members evaluates each member's
            // value, so an operation among them owes what it owes anywhere.
            return std::is_same_v<Node, vir::Binary> || std::is_same_v<Node, vir::Negation> ||
                   std::is_same_v<Node, vir::Minus> || std::is_same_v<Node, vir::Conversion> ||
                   std::is_same_v<Node, vir::Call> || std::is_same_v<Node, vir::Projection> ||
                   std::is_same_v<Node, vir::Element> || std::is_same_v<Node, vir::FormalEquality> ||
                   std::is_same_v<Node, vir::Aggregate> || std::is_same_v<Node, vir::InitializedRead> ||
                   std::is_same_v<Node, vir::Floating> || std::is_same_v<Node, vir::PlaceVersion>;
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

// Whether `operation` stands in `expression`; `guards` then ends with the
// conditions that select it there, as `collect` reads them.
bool selects(const vir::Expr& expression, const vir::Expr& operation, Guards& guards) {
    if (&expression == &operation) {
        return true;
    }
    const auto* choice = std::get_if<vir::Conditional>(&expression.node);
    const auto* binary = std::get_if<vir::Binary>(&expression.node);
    const bool chooses = choice != nullptr && choice->operands.size() == 3;
    const bool joins = binary != nullptr && (binary->op == vir::BinaryOp::And || binary->op == vir::BinaryOp::Or) &&
                       binary->operands.size() == 2 && binary->operands[0].type.is_boolean();
    if (chooses || joins) {
        const std::vector<vir::Expr>& operands = chooses ? choice->operands : binary->operands;
        if (selects(operands[0], operation, guards)) {
            return true;
        }
        guards.emplace_back(&operands[0], chooses || binary->op == vir::BinaryOp::And);
        if (selects(operands[1], operation, guards)) {
            return true;
        }
        guards.back().second = false;
        if (chooses && selects(operands[2], operation, guards)) {
            return true;
        }
        guards.pop_back();
        return false;
    }
    return std::visit(
        [&](const auto& node) {
            const auto within = [&](const std::vector<vir::Expr>& children) {
                return std::ranges::any_of(children,
                                           [&](const vir::Expr& child) { return selects(child, operation, guards); });
            };
            bool found = false;
            if constexpr (requires { node.extent; }) {
                found = within(node.extent);
            }
            if constexpr (requires { node.operands; }) {
                found = found || within(node.operands);
            }
            if constexpr (requires { node.arguments; }) {
                found = found || within(node.arguments);
            }
            return found;
        },
        expression.node);
}

bool contains(const vir::Expr& root, const vir::Expr& target) {
    Guards ignored;
    return selects(root, target, ignored);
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

std::optional<DefinednessSite> site_within(const vir::Expr& expression, const vir::Expr& operation) {
    DefinednessSite site{.operation = &operation, .guards = {}};
    if (!selects(expression, operation, site.guards)) {
        return std::nullopt;
    }
    return site;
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

// What a payload read in a specification owes: its value is in the state of
// the payload it reads, stated as the summary of the read states it.
std::expected<kernel::Proposition, Failure> payload_held(const vir::Expr& operation, const TermLowerer& lower) {
    const auto* call = std::get_if<vir::Call>(&operation.node);
    if (call == nullptr || !call->library.has_value() || call->arguments.size() != 1) {
        return malformed(operation);
    }
    const std::optional<kernel::Type> type = core_type(call->arguments.front().type);
    if (!type.has_value()) {
        return malformed(operation);
    }
    auto value = lower(call->arguments.front());
    if (!value) {
        return std::unexpected(value.error());
    }
    std::optional<kernel::Proposition> held =
        payload_state(call->library->container, *type, call->library->projection, std::move(*value));
    if (!held.has_value()) {
        return malformed(operation);
    }
    return std::move(*held);
}

// Membership of the declared verification type, not of the candidate's
// erased expression type. A caller that has no predicate inventory cannot
// silently discharge a refinement condition.
std::expected<std::optional<kernel::Proposition>, Failure> member_at(const Program* program, const vir::Type& type,
                                                                     const kernel::Term& term,
                                                                     const vir::Expr& operation,
                                                                     const TermLowerer& lower, IndexContext indices) {
    if (!math_collections::requires_membership(type))
        return std::optional<kernel::Proposition>{};
    if (program != nullptr)
        return contracts::membership(*program, type, term, &lower, nullptr, indices.applications, indices.binders);
    if (math_collections::natural(type) && !type.is_refined())
        return std::optional<kernel::Proposition>{math_collections::nonnegative(term)};
    return std::unexpected(Failure{
        "verification-type membership requires a resolved predicate inventory", operation.provenance.range.begin, {}});
}

std::expected<kernel::Proposition, Failure> formal_membership(const vir::Expr& operation, const TermLowerer& lower,
                                                              const Program* program, IndexContext indices) {
    const auto* equality = std::get_if<vir::FormalEquality>(&operation.node);
    if (equality == nullptr || equality->operands.size() != 2)
        return malformed(operation);
    std::optional<kernel::Proposition> required;
    for (const auto& operand : equality->operands) {
        if (operand.type != equality->operand_type)
            return malformed(operation);
        auto term = lower(operand);
        if (!term)
            return std::unexpected(term.error());
        auto member = member_at(program, equality->operand_type, *term, operation, lower, indices);
        if (!member)
            return std::unexpected(member.error());
        required = conjoined(std::move(required), std::move(*member));
    }
    // The site exists only when membership is required. A collection with an
    // unrestricted key and value may have no further predicate; the trivial
    // equality is an ordinary checked proof obligation, not trusted evidence.
    if (!required)
        return kernel::Proposition::equality(kernel::Type{kernel::kBoolean}, kernel::Term::literal(kernel::kBoolean, 1),
                                             kernel::Term::literal(kernel::kBoolean, 1));
    return std::move(*required);
}

std::expected<kernel::Proposition, Failure> collection_access(const vir::Expr& operation, const TermLowerer& lower,
                                                              const Program* program, IndexContext indices) {
    if (const auto* subject = math_collections::length_subject(operation)) {
        const auto collection = math_collections::shape(subject->type);
        if (!collection || !math_collections::natural(operation.type) || operation.type.is_refined())
            return malformed(operation);
        auto value = lower(*subject);
        if (!value)
            return std::unexpected(value.error());
        return math_collections::nonnegative(math_collections::length(*collection, *value));
    }
    const auto access = math_collections::access(operation);
    if (!access)
        return malformed(operation);
    auto subject = lower(*access->subject);
    auto key = lower(*access->key);
    if (!subject || !key)
        return std::unexpected(!subject ? subject.error() : key.error());
    auto key_member = member_at(program, *access->key_type, *key, operation, lower, indices);
    if (!key_member)
        return std::unexpected(key_member.error());
    std::optional<kernel::Proposition> condition = std::move(*key_member);
    if (access->partial) {
        auto bound = math_collections::guard(access->collection, *subject, *key);
        if (!bound)
            return malformed(operation);
        condition = conjoined(std::move(condition), std::move(bound));
    }
    if (math_collections::requires_membership(*access->result_type)) {
        auto observed = lower(operation);
        if (!observed)
            return std::unexpected(observed.error());
        auto member = member_at(program, *access->result_type, *observed, operation, lower, indices);
        if (!member)
            return std::unexpected(member.error());
        condition = conjoined(std::move(condition), std::move(*member));
    }
    if (!condition)
        return malformed(operation);
    return std::move(*condition);
}

} // namespace

std::expected<kernel::Proposition, Failure> definedness_condition(const DefinednessSite& site, const TermLowerer& lower,
                                                                  const Program* program, IndexContext indices) {
    const vir::Expr& operation = *site.operation;
    if (site.kind == Definedness::Precondition) {
        auto condition = applied(site, lower);
        if (!condition) {
            return condition;
        }
        return guarded(site, std::move(*condition), lower);
    }
    if (site.kind == Definedness::PayloadState) {
        auto condition = payload_held(operation, lower);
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
    if (site.kind == Definedness::ElementIndex) {
        const auto* bound = std::get_if<vir::ElementBound>(&operation.node);
        if (!bound || bound->operands.size() != 2 || bound->extent.size() != 1)
            return malformed(operation);
        const auto& index = bound->operands.front();
        const auto& extent = bound->extent.front();
        const auto i = core_type(index.type);
        const auto n = core_type(extent.type);
        if (!i || !i->is_integer() || !n || !n->is_integer())
            return malformed(operation);
        auto position = lower(index);
        if (!position)
            return std::unexpected(position.error());
        auto limit = lower(extent);
        if (!limit)
            return std::unexpected(limit.error());
        auto inside = exact_counts::inside(exact_counts::value(i->integer_type(), std::move(*position)),
                                           exact_counts::value(n->integer_type(), std::move(*limit)));
        return guarded(site, std::move(inside), lower);
    }
    if (site.kind == Definedness::FormalMembership) {
        auto condition = formal_membership(operation, lower, program, indices);
        if (!condition)
            return condition;
        return guarded(site, std::move(*condition), lower);
    }
    if (site.kind == Definedness::CollectionAccess) {
        auto condition = collection_access(operation, lower, program, indices);
        if (!condition)
            return condition;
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
        case Definedness::PayloadState:
        case Definedness::CollectionAccess:
        case Definedness::ElementIndex:
        case Definedness::FormalMembership:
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

namespace {

// The conditions `expression` owes: those constants decide apart from those
// they do not.
struct Owed {
    std::optional<kernel::Proposition> undecided;
    std::optional<kernel::Proposition> decided;
};

std::expected<Owed, Failure> conditions_of(const vir::Expr& expression, const TermLowerer& lower, Guarded guarded,
                                           const Program* program, IndexContext indices) {
    Owed owed;
    // One condition stated twice, such as the same conversion of both sides of
    // an equality, is stated once.
    std::vector<kernel::Proposition> stated;
    for (const DefinednessSite& site : definedness_sites(expression, guarded)) {
        auto condition = definedness_condition(site, lower, program, indices);
        if (!condition) {
            return std::unexpected(condition.error());
        }
        if (std::ranges::find(stated, *condition) != stated.end()) {
            continue;
        }
        stated.push_back(*condition);
        auto& joined = evidently_true(*condition) ? owed.decided : owed.undecided;
        joined = conjoined(std::move(joined), std::move(*condition));
    }
    return owed;
}

} // namespace

std::expected<std::optional<kernel::Proposition>, Failure> definedness_of(const vir::Expr& expression,
                                                                          const TermLowerer& lower, Guarded guarded,
                                                                          const Program* program,
                                                                          IndexContext indices) {
    return conditions_of(expression, lower, guarded, program, indices).transform([](Owed owed) {
        return std::move(owed.undecided);
    });
}

std::expected<std::optional<kernel::Proposition>, Failure> owed_definedness(const vir::Expr& expression,
                                                                            const TermLowerer& lower, Guarded guarded,
                                                                            const Program* program) {
    return conditions_of(expression, lower, guarded, program, {}).transform([](Owed owed) {
        return owed.undecided ? std::move(owed.undecided) : std::move(owed.decided);
    });
}

} // namespace cppl::obligations::detail
